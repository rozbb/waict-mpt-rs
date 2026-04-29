use std::collections::{BTreeMap, BTreeSet};

use sha2::{Digest, Sha256};

type Hash = [u8; 32];

pub struct Leaf {
    key: [u8; 32],
    value: [u8; 32],
}

/// A bit string of up to 256 bits
#[derive(Clone, Debug, PartialEq, Eq)]
struct Bitstring {
    // Invariant: every bit after bits_len is 0. This invariant is what makes PartialEq a well-formed
    // equality relation.
    // We count bytes starting at bits[0], and we count bits from least to most significant within
    // each byte
    bits: [u8; 32],
    bits_len: usize,
}

impl Bitstring {
    /// Creates a new bitstring from the given bits and length
    ///
    /// # Panics
    /// Panics if `bits_len > 256`.
    fn new(mut bits: [u8; 32], bits_len: usize) -> Self {
        assert!(bits_len <= 256, "bits_len must be <= 256");
        // Zero-pad the bits in the last byte
        let start_byte = bits_len / 8;
        let start_bit = bits_len % 8;
        bits[start_byte] &= 0xFF >> (8 - start_bit);
        // Zero-pad the remaining bytes
        for i in (start_byte + 1)..32 {
            bits[i] = 0;
        }

        // Invariant is maintained because of the zero-padding we did
        Bitstring { bits, bits_len }
    }

    /// Returns the size of the common prefix between this bitstring and the other
    ///
    /// # Panics
    /// Panics if `self.bits = other.bits` and `self.bits_len = other.bits_len = 256`.
    fn similarity(&self, other: &Bitstring) -> u8 {
        // This assert means lets us cast our output to u8 below
        assert!(
            self.bits != other.bits || self.bits_len != 256 || other.bits_len != 256,
            "Cannot compute similarity of two equal full-length bitstrings"
        );

        let max_bits_len = core::cmp::max(self.bits_len, other.bits_len);
        let max_bytes_len = max_bits_len / 8;

        // First compute the similarity of the leading full bytes
        let mut similarity = 0;
        for (b1, b2) in self
            .bits
            .iter()
            .take(max_bytes_len)
            .zip(other.bits.iter().take(max_bytes_len))
        {
            let byte_sim = (b1 ^ b2).leading_zeros();
            similarity += byte_sim;

            // If the bytes don't fully agree, then the common prefix stops at this byte
            if byte_sim < 8 {
                return similarity as u8;
            }
        }

        // Now compute the similarity of the first non-full byte, if there is one
        if max_bytes_len == 256 {
            return similarity as u8;
        }
        // XOR the two bytes and return min(leadingZeros, numBitsBeingCompared)
        let num_bits_to_compare = max_bits_len - 8 * max_bytes_len;
        let xor = self.bits[max_bytes_len] ^ other.bits[max_bytes_len];
        let last_bits_similarity = core::cmp::min(xor.leading_zeros(), num_bits_to_compare as u32);
        similarity += last_bits_similarity;

        similarity as u8
    }

    /// Computes the common prefix bitstring of this bitstring and another
    fn common_prefix(&self, other: &Bitstring) -> Bitstring {
        let prefix_bitlen = self.similarity(other) as usize;
        let prefix_bytelen = prefix_bitlen / 8;

        let mut bits = [0u8; 32];

        // Copy the full bytes
        bits.copy_from_slice(&self.bits[..prefix_bytelen]);
        // Copy the partial byte, if there is one
        if prefix_bitlen % 8 != 0 {
            // Copy the bottom `prefix_bitlen % 8` bits from self, padding the rest with zeros
            bits[prefix_bytelen] = self.bits[prefix_bytelen] & (0xFF >> (8 - (prefix_bitlen % 8)));
        }

        Bitstring {
            // Invariant is kept because bits is initialized to 0 and the last byte is 0-padded
            bits,
            bits_len: prefix_bitlen,
        }
    }
}

impl core::cmp::PartialOrd for Bitstring {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        // If the lengths are different, the shorter one is lexicographically smaller
        let len_cmp = self.bits_len.cmp(&other.bits_len);
        if len_cmp != std::cmp::Ordering::Equal {
            return Some(len_cmp);
        }
        // Otherwise compare the bits
        // This uses the invariant because it means that if the first n bits are equal,
        // then the remaining bits are all 0, so this will return Equal
        Some(self.bits.cmp(&other.bits))
    }
}

impl core::cmp::Ord for Bitstring {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Can unwrap because partial_cmp returns Some for all Bitstring
        self.partial_cmp(other).unwrap()
    }
}

type Prefix = Bitstring;

#[derive(Clone, Debug)]
struct InteriorNode {
    /// The tree hash up to this node
    hash: Hash,
    /// The prefixes of the left and right child nodes, if they exist
    children: Option<(Prefix, Prefix)>,
}

impl From<Leaf> for InteriorNode {
    fn from(leaf: Leaf) -> Self {
        let hash = Sha256::new()
            .chain_update([0x00])
            .chain_update(leaf.key)
            .chain_update(leaf.value)
            .finalize()
            .into();
        InteriorNode {
            hash,
            children: None,
        }
    }
}

/// Computes the parent node of two child nodes
///
/// # Panics
/// Panics if one node is a prefix of the other, or they are equal
fn compute_parent(
    (left_prefix, left_node): (&Prefix, &InteriorNode),
    (right_prefix, right_node): (&Prefix, &InteriorNode),
) -> InteriorNode {
    let prefix = left_prefix.common_prefix(right_prefix);
    assert!(
        prefix != *left_prefix && prefix != *right_prefix,
        "One node is a prefix of the other"
    );
    // We can cast to u8 because it's impossible that the prefix is 256 bits long, since the input
    // nodes would have to be equal
    let prefix_len = prefix.bits_len as u8;

    // Sort the children
    let child_hashes = if left_prefix < right_prefix {
        (left_node.hash, right_node.hash)
    } else {
        (right_node.hash, left_node.hash)
    };

    let hash = Sha256::new()
        .chain_update([0x01, prefix_len])
        .chain_update(child_hashes.0)
        .chain_update(child_hashes.1)
        .finalize()
        .into();
    InteriorNode {
        hash,
        children: None,
    }
}

/// Returns all prefixes of all key that need to be fetched, i.e., the direct paths
fn set_leaf_stage1(keys: BTreeSet<[u8; 32]>) -> BTreeSet<Prefix> {
    unimplemented!()
}

// Returns more prefixes to fetch
fn set_leaf_stage2(
    keys: BTreeSet<[u8; 32]>,
    stage1_result: BTreeMap<Prefix, InteriorNode>,
) -> BTreeSet<Prefix> {
    unimplemented!()
}

/// Returns a list of InteriorNodes that need to be updated in the tree
fn set_leaf_stage3(
    key_values: ([u8; 32], [u8; 32]),
    stage1_2_results: BTreeMap<Prefix, InteriorNode>,
) -> Vec<InteriorNode> {
    unimplemented!()
}

#[cfg(test)]
mod tests {
    use super::*;
}
