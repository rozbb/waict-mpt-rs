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

        // Do some zero-padding if the length is less than 256
        if bits_len < 256 {
            let first_nonfull_byte = bits_len / 8;
            let num_final_bits = bits_len % 8;
            if num_final_bits > 0 {
                // Zero-pad the high bits in the partial byte
                bits[first_nonfull_byte] &= 0xFF >> (8 - num_final_bits);
                // Zero-pad the remaining bytes
                bits.iter_mut()
                    .skip(first_nonfull_byte + 1)
                    .for_each(|b| *b = 0);
            } else {
                // No partial byte; zero everything from first_nonfull_byte onward
                bits.iter_mut()
                    .skip(first_nonfull_byte)
                    .for_each(|b| *b = 0);
            }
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
            // We count trailing zeros because we index bytes from LSB to MSB
            let byte_sim = (b1 ^ b2).trailing_zeros();
            similarity += byte_sim;

            // If the bytes don't fully agree, then the common prefix stops at this byte
            if byte_sim < 8 {
                return similarity as u8;
            }
        }

        // Now compute the similarity of the first non-full byte, if there is one
        if max_bytes_len == 32 {
            return similarity as u8;
        }
        // XOR the two bytes and return min(trailingZeros, numBitsBeingCompared)
        let num_bits_to_compare = max_bits_len - 8 * max_bytes_len;
        let xor = self.bits[max_bytes_len] ^ other.bits[max_bytes_len];
        let last_bits_similarity = core::cmp::min(xor.trailing_zeros(), num_bits_to_compare as u32);
        similarity += last_bits_similarity;

        similarity as u8
    }

    /// Computes the common prefix bitstring of this bitstring and another
    fn common_prefix(&self, other: &Bitstring) -> Bitstring {
        let prefix_bitlen = self.similarity(other) as usize;
        let prefix_bytelen = prefix_bitlen / 8;

        let mut bits = [0u8; 32];

        // Copy the full bytes
        bits[..prefix_bytelen].copy_from_slice(&self.bits[..prefix_bytelen]);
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

    // ==================== Bitstring::new ====================

    #[test]
    fn new_full_256_bits() {
        let bits = [0xFF; 32];
        let bs = Bitstring::new(bits, 256);
        assert_eq!(bs.bits, bits);
        assert_eq!(bs.bits_len, 256);
    }

    #[test]
    fn new_zero_length() {
        let bits = [0xFF; 32];
        let bs = Bitstring::new(bits, 0);
        assert_eq!(bs.bits, [0u8; 32]);
        assert_eq!(bs.bits_len, 0);
    }

    #[test]
    fn new_byte_aligned_length() {
        let bits = [0xFF; 32];
        let bs = Bitstring::new(bits, 8);
        assert_eq!(bs.bits[0], 0xFF);
        for i in 1..32 {
            assert_eq!(bs.bits[i], 0, "byte {} should be zero", i);
        }
        assert_eq!(bs.bits_len, 8);
    }

    #[test]
    fn new_byte_aligned_16() {
        let bits = [0xFF; 32];
        let bs = Bitstring::new(bits, 16);
        assert_eq!(bs.bits[0], 0xFF);
        assert_eq!(bs.bits[1], 0xFF);
        for i in 2..32 {
            assert_eq!(bs.bits[i], 0, "byte {} should be zero", i);
        }
    }

    #[test]
    fn new_partial_byte_zeroes_high_bits() {
        // bits_len = 3 means keep only 3 bits of byte 0
        let bits = [0xFF; 32];
        let bs = Bitstring::new(bits, 3);
        // This mask depends on bit ordering convention (see Bug 4 note).
        // Current code: 0xFF >> (8 - 3) = 0xFF >> 5 = 0b0000_0111 (keeps low 3 bits)
        assert_eq!(bs.bits[0], 0b0000_0111);
        for i in 1..32 {
            assert_eq!(bs.bits[i], 0);
        }
    }

    #[test]
    fn new_preserves_bits_within_length() {
        let mut bits = [0u8; 32];
        bits[0] = 0b1010_1010;
        bits[1] = 0b1100_0011;
        let bs = Bitstring::new(bits, 12);
        assert_eq!(bs.bits[0], 0b1010_1010);
        // 12 bits = 1 full byte + 4 bits. Mask: 0xFF >> 4 = 0x0F
        assert_eq!(bs.bits[1], 0b0000_0011);
    }

    #[test]
    #[should_panic(expected = "bits_len must be <= 256")]
    fn new_panics_on_oversized_length() {
        Bitstring::new([0; 32], 257);
    }

    // ==================== PartialEq ====================

    #[test]
    fn eq_same_bits_same_len() {
        let a = Bitstring::new([0xAB; 32], 5);
        let b = Bitstring::new([0xAB; 32], 5);
        assert_eq!(a, b);
    }

    #[test]
    fn eq_different_trailing_bits_ignored() {
        // Trailing bits beyond bits_len should be zeroed by new, so these should be equal
        let mut bits_a = [0u8; 32];
        bits_a[0] = 0b0000_0011;
        let mut bits_b = [0u8; 32];
        bits_b[0] = 0b1111_1111;
        let a = Bitstring::new(bits_a, 2);
        let b = Bitstring::new(bits_b, 2);
        assert_eq!(a, b);
    }

    #[test]
    fn neq_different_length_same_bits() {
        let a = Bitstring::new([0; 32], 3);
        let b = Bitstring::new([0; 32], 4);
        assert_ne!(a, b);
    }

    // ==================== PartialOrd / Ord ====================

    #[test]
    fn ord_shorter_is_less() {
        let a = Bitstring::new([0xFF; 32], 3);
        let b = Bitstring::new([0x00; 32], 5);
        assert!(a < b, "shorter bitstring should be less regardless of bits");
    }

    #[test]
    fn ord_same_length_compares_bits() {
        let mut bits_a = [0u8; 32];
        bits_a[0] = 0b0000_0001;
        let mut bits_b = [0u8; 32];
        bits_b[0] = 0b0000_0010;
        let a = Bitstring::new(bits_a, 3);
        let b = Bitstring::new(bits_b, 3);
        assert!(a < b, "lexicographic byte comparison");
    }

    #[test]
    fn ord_equal() {
        let a = Bitstring::new([0xAB; 32], 5);
        let b = Bitstring::new([0xAB; 32], 5);
        assert_eq!(a.cmp(&b), std::cmp::Ordering::Equal);
    }

    // ==================== similarity ====================

    #[test]
    fn similarity_identical_short() {
        let a = Bitstring::new([0xAB; 32], 5);
        let b = Bitstring::new([0xAB; 32], 5);
        // Identical bitstrings of length 5 should have similarity 5
        assert_eq!(a.similarity(&b), 5);
    }

    #[test]
    fn similarity_completely_different() {
        let mut bits_a = [0u8; 32];
        let bits_b = [0u8; 32];
        // Make bit 0 (LSB) differ
        bits_a[0] = 0b0000_0001;
        let a = Bitstring::new(bits_a, 1);
        let b = Bitstring::new(bits_b, 1);
        assert_eq!(a.similarity(&b), 0);
    }

    #[test]
    fn similarity_one_bit_common_prefix() {
        let mut bits_a = [0u8; 32];
        let mut bits_b = [0u8; 32];
        // LSB-first: bits_a and bits_b share bit 0 (LSB) but differ at bit 1
        bits_a[0] = 0b0000_0001;
        bits_b[0] = 0b0000_0011;
        let a = Bitstring::new(bits_a, 8);
        let b = Bitstring::new(bits_b, 8);
        assert_eq!(a.similarity(&b), 1);
    }

    #[test]
    fn similarity_partial_byte_boundary() {
        let mut bits_a = [0u8; 32];
        let mut bits_b = [0u8; 32];
        // LSB-first: both share bit 0, differ at bit 1
        bits_a[0] = 0b0000_0111;
        bits_b[0] = 0b0000_0101;
        let a = Bitstring::new(bits_a, 3);
        let b = Bitstring::new(bits_b, 3);
        // XOR = 0b0000_0010, trailing_zeros = 1, min(1, 3) = 1
        assert_eq!(a.similarity(&b), 1);
    }

    #[test]
    fn similarity_empty_bitstrings() {
        let a = Bitstring::new([0; 32], 0);
        let b = Bitstring::new([0; 32], 0);
        assert_eq!(a.similarity(&b), 0);
    }

    #[test]
    fn similarity_different_lengths() {
        let a = Bitstring::new([0; 32], 3);
        let b = Bitstring::new([0; 32], 7);
        // Both are all zeros, so all bits match up to max_bits_len = 7
        assert_eq!(a.similarity(&b), 7);
    }

    #[test]
    fn similarity_full_length_different() {
        let mut bits_a = [0u8; 32];
        let bits_b = [0u8; 32];
        bits_a[31] = 0x01;
        let a = Bitstring::new(bits_a, 255);
        let b = Bitstring::new(bits_b, 255);
        // Should not panic — 255 bits means max_bytes_len = 31
        let _sim = a.similarity(&b);
    }

    // ==================== common_prefix ====================

    #[test]
    fn common_prefix_identical_short() {
        let a = Bitstring::new([0xAB; 32], 5);
        let b = Bitstring::new([0xAB; 32], 5);
        let prefix = a.common_prefix(&b);
        assert_eq!(prefix.bits_len, 5);
        assert_eq!(prefix.bits[0], a.bits[0]);
    }

    #[test]
    fn common_prefix_no_common_bits() {
        let mut bits_a = [0u8; 32];
        let bits_b = [0u8; 32];
        // LSB-first: bit 0 differs
        bits_a[0] = 0b0000_0001;
        let a = Bitstring::new(bits_a, 4);
        let b = Bitstring::new(bits_b, 4);
        let prefix = a.common_prefix(&b);
        assert_eq!(prefix.bits_len, 0);
    }

    #[test]
    fn common_prefix_multi_byte() {
        let mut bits_a = [0u8; 32];
        let mut bits_b = [0u8; 32];
        bits_a[0] = 0xFF;
        bits_a[1] = 0xFF;
        bits_a[2] = 0b0000_1010;
        bits_b[0] = 0xFF;
        bits_b[1] = 0xFF;
        bits_b[2] = 0b0000_1100;
        let a = Bitstring::new(bits_a, 20);
        let b = Bitstring::new(bits_b, 20);
        let prefix = a.common_prefix(&b);
        // The first 16 bits (2 full bytes) match. In byte 2: XOR = 0b0000_0110,
        // trailing_zeros = 1, so 1 more bit matches. Total = 17.
        assert_eq!(prefix.bits_len, 17);
    }

    #[test]
    fn common_prefix_is_valid_bitstring() {
        // The returned prefix should satisfy the zero-padding invariant
        let mut bits_a = [0u8; 32];
        let mut bits_b = [0u8; 32];
        bits_a[0] = 0b0000_0111;
        bits_b[0] = 0b0000_0011;
        let a = Bitstring::new(bits_a, 4);
        let b = Bitstring::new(bits_b, 4);
        let prefix = a.common_prefix(&b);
        // Verify trailing bits are zero
        if prefix.bits_len < 8 {
            let mask = if prefix.bits_len == 0 {
                0x00
            } else {
                0xFF >> (8 - (prefix.bits_len % 8))
            };
            assert_eq!(
                prefix.bits[0] & !mask,
                0,
                "bits beyond bits_len should be zero"
            );
        }
    }
}
