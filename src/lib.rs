use std::collections::{BTreeMap, BTreeSet};

use sha2::{Digest, Sha256};

#[cfg(test)]
mod test_util;

pub type Hash = [u8; 32];

/// A bit string of up to 256 bits
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bitstring {
    // Invariant: every bit after bits_len is 0. This invariant is what makes PartialEq a well-formed
    // equality relation.
    // We count bytes starting at bits[0], and we count bits from most to least significant within
    // each byte
    bits: [u8; 32],
    bits_len: usize,
}

impl Bitstring {
    /// Creates a new bitstring from the given bits and length
    ///
    /// # Panics
    /// Panics if `bits_len > 256`.
    pub fn new(mut bits: [u8; 32], bits_len: usize) -> Self {
        assert!(bits_len <= 256, "bits_len must be <= 256");

        // Do some zero-padding if the length is less than 256
        if bits_len < 256 {
            let first_nonfull_byte = bits_len / 8;
            let num_final_bits = bits_len % 8;
            if num_final_bits > 0 {
                // Zero-pad the low bits in the partial byte
                bits[first_nonfull_byte] &= 0xFF << (8 - num_final_bits);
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

    pub fn bits(&self) -> &[u8; 32] {
        &self.bits
    }

    pub fn bits_len(&self) -> usize {
        self.bits_len
    }

    /// Returns the size of the common prefix between this bitstring and the other
    ///
    /// # Panics
    /// Panics if `self.bits = other.bits` and `self.bits_len = other.bits_len = 256`.
    pub(crate) fn similarity(&self, other: &Bitstring) -> u8 {
        // This assert means lets us cast our output to u8 below
        assert!(
            self.bits != other.bits || self.bits_len != 256 || other.bits_len != 256,
            "Cannot compute similarity of two equal full-length bitstrings"
        );

        let min_bits_len = core::cmp::min(self.bits_len, other.bits_len);
        let min_bytes_len = min_bits_len / 8;

        // First compute the similarity of the leading full bytes
        let mut similarity = 0;
        for (b1, b2) in self
            .bits
            .iter()
            .take(min_bytes_len)
            .zip(other.bits.iter().take(min_bytes_len))
        {
            // We count leading zeros because we index bits from MSB to LSB
            let byte_sim = (b1 ^ b2).leading_zeros();
            similarity += byte_sim;

            // If the bytes don't fully agree, then the common prefix stops at this byte
            if byte_sim < 8 {
                return similarity as u8;
            }
        }

        // Now compute the similarity of the first non-full byte, if there is one
        if min_bytes_len == 32 {
            return similarity as u8;
        }
        // XOR the two bytes and return min(leadingZeros, numBitsBeingCompared)
        let num_bits_to_compare = min_bits_len - 8 * min_bytes_len;
        let xor = self.bits[min_bytes_len] ^ other.bits[min_bytes_len];
        let last_bits_similarity = core::cmp::min(xor.leading_zeros(), num_bits_to_compare as u32);
        similarity += last_bits_similarity;

        similarity as u8
    }

    /// Computes the common prefix bitstring of this bitstring and another
    ///
    /// # Panics
    /// Panics if `self.bits = other.bits` and `self.bits_len = other.bits_len = 256`.
    fn common_prefix(&self, other: &Bitstring) -> Bitstring {
        let prefix_bitlen = self.similarity(other) as usize;
        let prefix_bytelen = prefix_bitlen / 8;

        let mut bits = [0u8; 32];

        // Copy the full bytes
        bits[..prefix_bytelen].copy_from_slice(&self.bits[..prefix_bytelen]);
        // Copy the partial byte, if there is one
        if prefix_bitlen % 8 != 0 {
            // Copy the top `prefix_bitlen % 8` bits from self, padding the rest with zeros
            bits[prefix_bytelen] = self.bits[prefix_bytelen] & (0xFF << (8 - (prefix_bitlen % 8)));
        }

        Bitstring {
            // Invariant is kept because bits is initialized to 0 and the last byte is 0-padded
            bits,
            bits_len: prefix_bitlen,
        }
    }

    fn is_prefix_of(&self, other: &Bitstring) -> bool {
        // We can't run common_prefix on full-length equal bitstrings, so we break into cases
        if self != other {
            self.common_prefix(other) == *self
        } else {
            true
        }
    }
}

impl core::cmp::PartialOrd for Bitstring {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        // Lexicographic ordering on possibly different-length bitstrings
        // Compare the bytes first
        let byte_cmp = self.bits.cmp(&other.bits);
        // If they are not equal, return the result
        if byte_cmp != std::cmp::Ordering::Equal {
            return Some(byte_cmp);
        }
        // If all bytes are equal, the shorter one is lexicographically smaller
        Some(self.bits_len.cmp(&other.bits_len))
    }
}

impl core::cmp::Ord for Bitstring {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Can unwrap because partial_cmp returns Some for all Bitstring
        self.partial_cmp(other).unwrap()
    }
}

pub type Prefix = Bitstring;

#[derive(Copy, Clone, Debug, Hash, PartialEq, Eq)]
pub struct InteriorNode {
    /// The tree hash up to this node
    hash: Hash,
    /// The prefixes of the left and right child nodes, if they exist
    children: Option<(Prefix, Prefix)>,
}

impl InteriorNode {
    pub fn new(hash: Hash, children: Option<(Prefix, Prefix)>) -> Self {
        Self { hash, children }
    }

    pub fn hash(&self) -> &Hash {
        &self.hash
    }

    pub fn children(&self) -> Option<(Prefix, Prefix)> {
        self.children
    }
}

pub fn leaf_to_interior(key: [u8; 32], value: [u8; 32]) -> (Prefix, InteriorNode) {
    let hash = Sha256::new()
        .chain_update([0x00])
        .chain_update(key)
        .chain_update(value)
        .finalize()
        .into();

    let node = InteriorNode {
        hash,
        children: None,
    };

    (Bitstring::new(key, 256), node)
}

/// Comptues the parent hash of two children whose parent has the given prefix. The children are
/// assumed to be in left-right order.
///
/// # Panics
/// Panics if `parent_prefix` is a length-256 prefix
pub(crate) fn compute_parent_hash(
    left_node_hash: &Hash,
    right_node_hash: &Hash,
    parent_prefix: &Prefix,
) -> Hash {
    assert!(
        parent_prefix.bits_len < 256,
        "Parent prefix cannot be 256 bits long"
    );

    // We can cast to u8 because it's impossible that the prefix is 256 bits long, since the input
    // nodes would have to be equal
    let parent_prefix_len = parent_prefix.bits_len as u8;

    Sha256::new()
        .chain_update([0x01, parent_prefix_len])
        .chain_update(parent_prefix.bits)
        .chain_update(left_node_hash)
        .chain_update(right_node_hash)
        .finalize()
        .into()
}

/// Computes the parent node of two child nodes, as well as the parent's prefix. the children can be
/// in any order.
///
/// # Panics
/// Panics if one node is a prefix of the other, or they are equal
pub(crate) fn compute_parent(
    (prefix1, node_hash1): &(Prefix, Hash),
    (prefix2, node_hash2): &(Prefix, Hash),
) -> (Prefix, InteriorNode) {
    let parent_prefix = prefix1.common_prefix(prefix2);
    assert!(
        parent_prefix != *prefix1 && parent_prefix != *prefix2,
        "One node is a prefix of the other: {:?} and {:?}. Parent is {:?}",
        prefix1,
        prefix2,
        parent_prefix
    );

    // Sort the children
    let child_hashes = if prefix1 < prefix2 {
        (node_hash1, node_hash2)
    } else {
        (node_hash2, node_hash1)
    };
    let child_prefixes = if prefix1 < prefix2 {
        (*prefix1, *prefix2)
    } else {
        (*prefix2, *prefix1)
    };

    // This doesn't panic because parent_prefix is not length-256 because it is computed via
    // `common_prefix`. And the only case where `common_prefix` wouldn't return a value of strictly
    // lower length is if one was a prefix of the other. But that case is explicitly forbidden.
    let hash = compute_parent_hash(child_hashes.0, child_hashes.1, &parent_prefix);

    (
        parent_prefix,
        InteriorNode {
            hash,
            children: Some(child_prefixes),
        },
    )
}

/// Stage 1: Grab all the nodes on the tree that are on the direct path from the key to the root
pub fn single_set_leaf_stage1(key: [u8; 32]) -> BTreeSet<Prefix> {
    // The direct path is all the prefixes of the key
    (0..256).map(|i| Bitstring::new(key, i)).collect()
}

/// Stage 1: Grab all the nodes on the tree that are on the direct path from the keys to the root
pub fn set_leaf_stage1(keys: &[&[u8; 32]]) -> BTreeSet<Prefix> {
    // The direct path is all the prefixes of the key
    keys.iter()
        .flat_map(|key| (0..256).map(|i| Bitstring::new(**key, i)))
        .collect()
}

// Stage 2: Grab all the nodes on the tree that are on the copath from the key to the root. These
// are necessary to recompute hashes. `stage1_result` is the set of nodes that were requested by
// `set_leaf_stage1`.
pub fn single_set_leaf_stage2(
    key: [u8; 32],
    stage1_result: &BTreeMap<Prefix, InteriorNode>,
) -> BTreeSet<Prefix> {
    let key = Bitstring::new(key, 256);
    stage1_result
        .values()
        .flat_map(|node| {
            if let Some(children) = node.children.as_ref() {
                // If one of the children is on the direct path, the other child is on the copath
                if children.0.is_prefix_of(&key) {
                    vec![children.1]
                } else if children.1.is_prefix_of(&key) {
                    vec![children.0]
                } else {
                    // If neither child is on the direct path, then these are the last nodes that
                    // we'll need for insertion. They will both be on the copath: one will be the
                    // sibling of our inserted node, and the other will be the sibling of the parent
                    // we create.
                    vec![children.0, children.1]
                }
            } else {
                vec![]
            }
        })
        .collect()
}

// Returns the prefixes that need to be fetched next. `tree_so_far` MUST contain the root if it
// exists.  Call this, fetch the returned prefixes, and repeat until this returns the empty vector.
// Also returns empty vector when the input tree is empty
pub fn get_path_and_copath_iterative(
    key: [u8; 32],
    tree_so_far: &BTreeMap<Prefix, InteriorNode>,
) -> Vec<Prefix> {
    if tree_so_far.is_empty() {
        return Vec::new();
    }

    let key = Prefix::new(key, 256);

    // Find more nodes on the direct path and copath by traversing the tree
    let (_, root) = tree_so_far.iter().next().unwrap();

    // Traverse the direct path, bottoming out when there are no chidlren left
    let mut cur_node = root;
    while cur_node.children.is_some() {
        // Get the children prefixes
        let (left_child_prefix, right_child_prefix) = cur_node.children.unwrap();

        // Get the children
        let (left_child, right_child) = match (
            tree_so_far.get(&left_child_prefix),
            tree_so_far.get(&right_child_prefix),
        ) {
            (Some(l), Some(r)) => (l, r),
            // If one or both children don't exist, that's the next thing to fetch
            (Some(_), None) => return vec![right_child_prefix],
            (None, Some(_)) => return vec![left_child_prefix],
            (None, None) => return vec![left_child_prefix, right_child_prefix],
        };

        // Recurse on the child that's on the direct path to the key
        if left_child_prefix.is_prefix_of(&key) {
            cur_node = left_child;
        } else {
            cur_node = right_child;
        }
    }

    // If there are no children, we're done
    Vec::new()
}

// Batch version of get_path_and_copath
pub fn batch_get_path_and_copath_iterative(
    keys: &[&[u8; 32]],
    tree_so_far: &BTreeMap<Prefix, InteriorNode>,
) -> BTreeSet<Prefix> {
    keys.iter()
        .flat_map(|key| get_path_and_copath_iterative(**key, tree_so_far))
        .collect()
}

// Stage 2: Grab all the nodes on the tree that are on the copath from the keys to the root. These
// are necessary to recompute hashes. `stage1_result` is the set of nodes that were requested by
// `set_leaf_stage1`.
//
// For the batch case, the union of copath nodes across all keys is exactly: all children of
// stage1_result nodes that aren't already in stage1_result. A child is either a direct-path node
// (already in stage1_result) or a copath node for at least one key (needs fetching).
pub fn set_leaf_stage2(
    _keys: &[&[u8; 32]],
    stage1_result: &BTreeMap<Prefix, InteriorNode>,
) -> BTreeSet<Prefix> {
    stage1_result
        .values()
        .flat_map(|node| node.children().into_iter().flat_map(|(l, r)| [l, r]))
        .filter(|child| !stage1_result.contains_key(child))
        .collect()
}

// Returns the interior nodes that need to be updated. `root` is the root of the tree (`None` if the
// tree is empty), and `all_results` is the combined map of all the entries fetched after stage1 and
// stage2
pub fn single_set_leaf_stage3(
    key: [u8; 32],
    value: [u8; 32],
    root: Option<(Prefix, InteriorNode)>,
    all_results: &mut BTreeMap<Prefix, InteriorNode>,
) -> BTreeMap<Prefix, InteriorNode> {
    let (prefix, node) = leaf_to_interior(key, value);
    root.map(|(p, n)| all_results.insert(p, n));

    // Property: all_results contains is subtree of the real tree. That is, every element can be
    // reached by descending from the root, which is the smallest key in the map

    // Our output
    let mut ret = BTreeMap::new();
    ret.insert(prefix.clone(), node.clone());

    // Base case: if there are no results, the tree is empty, so just return the node to insert
    if all_results.is_empty() {
        // Insert the new node into all_results because we will use that later for inclusion proofs
        // or repeated insertion. If this is an overwrite, we will recompute the parents anyway
        all_results.insert(prefix, node);
        return ret;
    }

    // Otherwise, first find the nearest neighbor to node out of all the provided prefixes, by similarity
    let Some(nearest_neighbor_prefix) = find_nearest_neighbor_in_tree(&prefix, all_results) else {
        // If the nearest neighbor is None, that means either the tree is empty (not possible;
        // handled in the base case above), or the root is this prefix. In that case, we have no
        // direct path to recompute
        all_results.insert(prefix, node);
        return ret;
    };

    // Create the parent for the node we're inserting. If the parent already exists, then this just
    // recomputes it wrt the new hash. If it doesn't exist, then this creates it.
    let parent_prefix = {
        // This will be the sibling of our inserted node. It may already be its current sibling.
        let nearest_neighbor = *all_results.get(&nearest_neighbor_prefix).unwrap();

        // Now merge the node with its nearest neighbor
        let (parent_prefix, parent_node) = compute_parent(
            &(prefix, node.hash),
            &(nearest_neighbor_prefix, nearest_neighbor.hash),
        );
        // Add the new node to our return value
        ret.insert(parent_prefix, parent_node);
        // Also insert the leaf and parent into the results map so ancestor recomputation can find them
        all_results.insert(parent_prefix, parent_node);
        all_results.insert(prefix, node);

        parent_prefix
    };
    // At this point the tree property of all_results is broken: if we did indeed create a new
    // parent node, then parent_prefix not referenced by any existing node. We will fix this
    // below during ancestor recomputation.

    // Update the direct path nodes to the new parent
    // For each truncation of the new node's prefix, see if that node exists. If so, we need to
    // recompute the hash
    for i in (0..parent_prefix.bits_len).rev() {
        let candidate_ancestor_prefix = Prefix::new(parent_prefix.bits, i);
        if let Some(candidate_ancestor) = all_results.get_mut(&candidate_ancestor_prefix) {
            // Get the children and recompute this ancestor
            let mut children_prefixes = candidate_ancestor
                .children
                .expect("ancestors must have children");

            // When we find the nearest neighbor's parent, we need to update its child pointer to
            // point to the new parent
            if children_prefixes.0 == nearest_neighbor_prefix {
                children_prefixes.0 = parent_prefix;
            } else if &children_prefixes.1 == &nearest_neighbor_prefix {
                children_prefixes.1 = parent_prefix;
            }

            // The children are guaranteed to be in the all_results map because they are on the
            // copath to the key or inserted in previous steps
            let children = (
                *all_results.get(&children_prefixes.0).unwrap(),
                *all_results.get(&children_prefixes.1).unwrap(),
            );

            // Recompute the ancestor with the new children values (one of them has an updated hash)
            let (_, new_candidate_ancestor) = compute_parent(
                &(children_prefixes.0, children.0.hash),
                &(children_prefixes.1, children.1.hash),
            );

            // Add this updated ancestor to the return map
            ret.insert(candidate_ancestor_prefix, new_candidate_ancestor);
            // Also update our working map with the new value
            all_results.insert(candidate_ancestor_prefix, new_candidate_ancestor);
        }
    }

    ret
}

/// Given a tree that may or may not contain `prefix`, finds the nearest neighbor. The distance is
/// via bitstring similarity plus prefix length tiebreaker (smaller is better). Returns `None` if
/// the tree is empty or contains just `prefix`. `tree` MUST have the property that it contains
/// every node on the direct path to `prefix`, as well as every node on the copath.
///
/// # Panics
/// Panics if there is a missing node on the copath to `prefix`
fn find_nearest_neighbor_in_tree(
    prefix: &Prefix,
    tree: &BTreeMap<Prefix, InteriorNode>,
) -> Option<Prefix> {
    // We must include the bits_len in the comparison because we might have a lot of nodes in tree,
    // including some that are parents of others. The definition of similarity has no tie-breaker
    // for when a node is equally similar to another node and its parent (this is because this can
    // never happen in the Inclusion function definition). We need this algorithm to choose the
    // shortest prefix in this situation, since that's effectively what single-insertion does.
    let key_func = |p: &Prefix| (p.similarity(prefix), core::cmp::Reverse(p.bits_len));

    // Get the root if it exists and isn't just the current node
    let Some(mut cur_node_prefix) = tree.keys().next().copied() else {
        return None;
    };
    if cur_node_prefix == *prefix {
        return None;
    }

    // Step through the tree starting at the root
    let mut cur_node = tree.get(&cur_node_prefix).unwrap();
    loop {
        let cur_score = key_func(&cur_node_prefix);
        if let Some((left_child_prefix, right_child_prefix)) = cur_node.children {
            // If our target prefix is our child, then the sibling is the nearest neighbor
            if left_child_prefix == *prefix {
                return Some(right_child_prefix);
            }
            if right_child_prefix == *prefix {
                return Some(left_child_prefix);
            }

            let left_score = key_func(&left_child_prefix);
            let right_score = key_func(&right_child_prefix);

            // Recurse right or left, based on the score
            // Note it cannot be the case that both children have a higher score than the parent.
            // One of them has to have a lower score than the parent because the parent =
            // common(left, right)
            if left_score > cur_score {
                cur_node_prefix = left_child_prefix;
                cur_node = tree.get(&cur_node_prefix).unwrap();
            } else if right_score > cur_score {
                cur_node_prefix = right_child_prefix;
                cur_node = tree.get(&cur_node_prefix).unwrap();
            } else {
                break;
            }
        } else {
            break;
        }
    }
    Some(cur_node_prefix)
}

// Returns the interior nodes that need to be updated. `root` is the root of the tree (`None` if the
// tree is empty), and `all_results` is the combined map of all the entries fetched after stage1 and
// stage2
pub fn set_leaf_stage3(
    keys_and_values: &[([u8; 32], [u8; 32])],
    root: Option<(Prefix, InteriorNode)>,
    all_results: &mut BTreeMap<Prefix, InteriorNode>,
) -> BTreeMap<Prefix, InteriorNode> {
    // We insert the root node into the all_results map, and then do not pass the root into the
    // underlying function. This is because the root is liable to change across computation. This
    // change will be tracked in all_results. We don't want to pass in a stale root 10 iterations
    // from now.
    root.map(|(p, n)| all_results.insert(p, n));

    keys_and_values
        .iter()
        .map(|(k, v)| single_set_leaf_stage3(*k, *v, None, all_results))
        .fold(BTreeMap::new(), |mut acc, map| {
            acc.extend(map);
            acc
        })
}

/// Returns the inclusion proof for the given key. `all_results` must be the `all_results` input
/// after calling `set_leaf_stage3`.
pub fn compute_inclusion_proof_after_single_set_leaf_stage3(
    key: [u8; 32],
    root: (Prefix, InteriorNode),
    all_results: &BTreeMap<Prefix, InteriorNode>,
) -> Vec<u8> {
    let key = Prefix::new(key, 256);
    let mut proof_segments = Vec::new();

    let mut cur_node = root;
    while cur_node.0 != key {
        let children = cur_node
            .1
            .children
            .expect("non-leaf node must have children");

        let is_left = children.0.is_prefix_of(&key);

        // Get and order the children on the direct path and copath
        let (directpath_node_prefix, copath_node_prefix) = if is_left {
            (children.0, children.1)
        } else {
            (children.1, children.0)
        };
        let copath_node = all_results
            .get(&copath_node_prefix)
            .expect("all_results must have the whole copath");
        let directpath_node = all_results
            .get(&directpath_node_prefix)
            .expect("all_results must have the whole copath");

        // Append this data to proof segments
        let sibling_hash = copath_node.hash;
        // We can cast to u8 because the current node is not a leaf
        proof_segments.push((is_left, cur_node.0.bits_len as u8, sibling_hash));

        // Go down one level
        cur_node = (directpath_node_prefix, *directpath_node);
    }

    // Concat proof segments in reverse order
    proof_segments.reverse();
    let mut proof = Vec::new();
    for (is_left, bits_len, sibling_hash) in proof_segments {
        // Each segment is is_left || bits_len || sibling_hash
        proof.extend_from_slice(&[is_left as u8, bits_len]);
        proof.extend_from_slice(&sibling_hash);
    }

    proof
}

#[must_use]
pub fn verify_inclusion_proof(
    key: [u8; 32],
    value: [u8; 32],
    root_hash: Hash,
    proof: &[u8],
) -> bool {
    // Go through the proof, building up the tree as we go
    let (mut cur_node_prefix, cur_node) = leaf_to_interior(key, value);
    let mut cur_node_hash = cur_node.hash;
    for chunk in proof.chunks_exact(2 + 32) {
        let is_left = chunk[0] != 0;
        let parent_bits_len = chunk[1];
        let sibling_hash = chunk[2..34].try_into().unwrap();

        // Sort the children
        let children_hashes = if is_left {
            (cur_node_hash, sibling_hash)
        } else {
            (sibling_hash, cur_node_hash)
        };

        // Compute the parent prefix
        let parent_prefix = Prefix::new(cur_node_prefix.bits, parent_bits_len as usize);

        // We now have everything to compute the hash and prefix of the next parent up the tree
        cur_node_hash = compute_parent_hash(&children_hashes.0, &children_hashes.1, &parent_prefix);
        cur_node_prefix = parent_prefix;
    }

    cur_node_hash == root_hash
}

#[cfg(test)]
mod tests {
    use rand::RngExt;

    use crate::test_util::{reference_inclusion_proof_and_root, reference_root};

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
    fn new_partial_byte_zeroes_low_bits() {
        // bits_len = 3 means keep only the top 3 bits of byte 0
        let bits = [0xFF; 32];
        let bs = Bitstring::new(bits, 3);
        // MSB-first: 0xFF << (8 - 3) = 0xFF << 5 = 0b1110_0000 (keeps top 3 bits)
        assert_eq!(bs.bits[0], 0b1110_0000);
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
        // 12 bits = 1 full byte + 4 bits. MSB mask: 0xFF << 4 = 0xF0
        assert_eq!(bs.bits[1], 0b1100_0000);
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
        bits_a[0] = 0b1100_0000;
        let mut bits_b = [0u8; 32];
        bits_b[0] = 0b1100_1111;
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
        let a = Bitstring::new([0x00; 32], 3);
        let b = Bitstring::new([0x00; 32], 5);
        assert!(
            a < b,
            "shorter bitstring should be less when bytes are equal"
        );
    }

    #[test]
    fn ord_same_length_compares_bits() {
        let mut bits_a = [0u8; 32];
        bits_a[0] = 0b0010_0000;
        let mut bits_b = [0u8; 32];
        bits_b[0] = 0b0100_0000;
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
        // Make bit 0 (MSB) differ
        bits_a[0] = 0b1000_0000;
        let a = Bitstring::new(bits_a, 1);
        let b = Bitstring::new(bits_b, 1);
        assert_eq!(a.similarity(&b), 0);
    }

    #[test]
    fn similarity_one_bit_common_prefix() {
        let mut bits_a = [0u8; 32];
        let mut bits_b = [0u8; 32];
        // MSB-first: bits_a and bits_b share bit 0 (MSB) but differ at bit 1
        bits_a[0] = 0b1000_0000;
        bits_b[0] = 0b1100_0000;
        let a = Bitstring::new(bits_a, 8);
        let b = Bitstring::new(bits_b, 8);
        assert_eq!(a.similarity(&b), 1);
    }

    #[test]
    fn similarity_partial_byte_boundary() {
        let mut bits_a = [0u8; 32];
        let mut bits_b = [0u8; 32];
        // MSB-first: both share bit 0, differ at bit 1
        bits_a[0] = 0b1110_0000;
        bits_b[0] = 0b1010_0000;
        let a = Bitstring::new(bits_a, 3);
        let b = Bitstring::new(bits_b, 3);
        // XOR = 0b0100_0000, leading_zeros = 1, min(1, 3) = 1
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
        // Both are all zeros, so all bits match up to min_bits_len = 3
        assert_eq!(a.similarity(&b), 3);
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
        // MSB-first: bit 0 (MSB) differs
        bits_a[0] = 0b1000_0000;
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
        bits_a[2] = 0b1010_0000;
        bits_b[0] = 0xFF;
        bits_b[1] = 0xFF;
        bits_b[2] = 0b1100_0000;
        let a = Bitstring::new(bits_a, 20);
        let b = Bitstring::new(bits_b, 20);
        let prefix = a.common_prefix(&b);
        // The first 16 bits (2 full bytes) match. In byte 2: XOR = 0b0110_0000,
        // leading_zeros = 1, so 1 more bit matches. Total = 17.
        assert_eq!(prefix.bits_len, 17);
    }

    #[test]
    fn common_prefix_is_valid_bitstring() {
        // The returned prefix should satisfy the zero-padding invariant
        let mut bits_a = [0u8; 32];
        let mut bits_b = [0u8; 32];
        bits_a[0] = 0b1110_0000;
        bits_b[0] = 0b1100_0000;
        let a = Bitstring::new(bits_a, 4);
        let b = Bitstring::new(bits_b, 4);
        let prefix = a.common_prefix(&b);
        // Verify trailing bits are zero
        if prefix.bits_len < 8 {
            let mask = if prefix.bits_len == 0 {
                0x00
            } else {
                0xFF << (8 - (prefix.bits_len % 8))
            };
            assert_eq!(
                prefix.bits[0] & !mask,
                0,
                "bits beyond bits_len should be zero"
            );
        }
    }

    // ==================== tree operations ====================

    /// Generates a key and value. The key is pseudorandom, a deterministic function of key_num. The
    /// value is properly random
    fn gen_key_and_value(rng: &mut impl rand::Rng, key_num: usize) -> ([u8; 32], [u8; 32]) {
        let key = Sha256::digest((key_num as u64).to_le_bytes());
        let mut value = [0u8; 32];
        rng.fill(&mut value);
        (key.into(), value)
    }

    #[derive(Default)]
    struct InMemoryTree(BTreeMap<Prefix, InteriorNode>);

    impl InMemoryTree {
        /// Returns the nodes for the given keys, if they exist
        fn batch_get(
            &self,
            keys: impl IntoIterator<Item = Prefix>,
        ) -> BTreeMap<Prefix, InteriorNode> {
            keys.into_iter()
                .filter_map(|prefix| self.0.get(&prefix).cloned().map(|node| (prefix, node)))
                .collect()
        }

        /// Returns the root node of the tree, if it exists (i.e., if the tree is nonempty)
        fn root(&self) -> Option<(Prefix, InteriorNode)> {
            self.0
                .iter()
                .min_by_key(|(p, _)| p.bits_len)
                .map(|(p, n)| (*p, *n))
        }

        /// Inserts the given key-value pair and returns the resulting inclusion proof
        fn insert(&mut self, key: [u8; 32], value: [u8; 32]) -> Vec<u8> {
            // Do stage1 and fetch the nodes
            let to_fetch = single_set_leaf_stage1(key);
            let stage1_nodes: BTreeMap<_, _> = self.batch_get(to_fetch);

            // Do stage2 and fetch the nodes and combine it with the stage1 nodes
            let to_fetch = single_set_leaf_stage2(key, &stage1_nodes);
            let stage2_nodes = self.batch_get(to_fetch);
            let mut combined_nodes: BTreeMap<_, _> =
                stage1_nodes.into_iter().chain(stage2_nodes).collect();

            // Do stage3 and update the tree
            let root = self.root();
            let new_nodes = single_set_leaf_stage3(key, value, root, &mut combined_nodes);
            new_nodes.into_iter().for_each(|(prefix, node)| {
                self.0.insert(prefix, node);
            });

            // Return the inclusion proof
            let new_root = self.root().unwrap();
            compute_inclusion_proof_after_single_set_leaf_stage3(key, new_root, &combined_nodes)
        }

        fn insert_using_iterative(&mut self, key: [u8; 32], value: [u8; 32]) -> Vec<u8> {
            let mut tree_view = if let Some(root) = self.root() {
                BTreeMap::from([root])
            } else {
                BTreeMap::new()
            };

            // Keep calling get_path_and_copath_iterative, fetching its requested prefixes, until it
            // returns None
            let mut nodes_to_fetch = get_path_and_copath_iterative(key, &tree_view);
            while !nodes_to_fetch.is_empty() {
                nodes_to_fetch.into_iter().for_each(|prefix| {
                    let val = self.0.get(&prefix).cloned().unwrap();
                    tree_view.insert(prefix, val);
                });
                nodes_to_fetch = get_path_and_copath_iterative(key, &tree_view);
            }

            // Finally do stage3 and update the tree
            let new_nodes = single_set_leaf_stage3(key, value, self.root(), &mut tree_view);
            new_nodes.into_iter().for_each(|(prefix, node)| {
                self.0.insert(prefix, node);
            });

            // Return the inclusion proof
            let new_root = self.root().unwrap();
            compute_inclusion_proof_after_single_set_leaf_stage3(key, new_root, &tree_view)
        }

        fn batch_insert_using_iterative(
            &mut self,
            keys_and_values: &[([u8; 32], [u8; 32])],
        ) -> Vec<u8> {
            let keys = keys_and_values.iter().map(|(k, _)| k).collect::<Vec<_>>();

            let mut tree_view = if let Some(root) = self.root() {
                BTreeMap::from([root])
            } else {
                BTreeMap::new()
            };

            // Keep calling get_path_and_copath_iterative, fetching its requested prefixes, until it
            // returns None
            let mut nodes_to_fetch = batch_get_path_and_copath_iterative(&keys, &tree_view);
            while !nodes_to_fetch.is_empty() {
                nodes_to_fetch.into_iter().for_each(|prefix| {
                    let val = self.0.get(&prefix).cloned().unwrap();
                    tree_view.insert(prefix, val);
                });
                nodes_to_fetch = batch_get_path_and_copath_iterative(&keys, &tree_view);
            }

            // Finally do stage3 and update the tree
            let new_nodes = set_leaf_stage3(keys_and_values, self.root(), &mut tree_view);
            new_nodes.into_iter().for_each(|(prefix, node)| {
                self.0.insert(prefix, node);
            });

            // Return the inclusion proof
            let new_root = self.root().unwrap();
            compute_inclusion_proof_after_single_set_leaf_stage3(
                **keys.last().unwrap(),
                new_root,
                &tree_view,
            )
        }

        /// Inserts all the given keys and values. Returns the root at the end of all insertions, as
        /// well as a proof for the last key
        fn batch_insert(&mut self, keys_and_values: &[([u8; 32], [u8; 32])]) -> (Hash, Vec<u8>) {
            let keys = keys_and_values.iter().map(|(k, _)| k).collect::<Vec<_>>();

            // Do stage1 and fetch the nodes
            let to_fetch = set_leaf_stage1(&keys);
            let stage1_nodes: BTreeMap<_, _> = self.batch_get(to_fetch);

            // Do stage2 and fetch the nodes and combine it with the stage1 nodes
            let to_fetch = set_leaf_stage2(&keys, &stage1_nodes);
            let stage2_nodes = self.batch_get(to_fetch);
            let mut combined_nodes: BTreeMap<_, _> =
                stage1_nodes.into_iter().chain(stage2_nodes).collect();

            // Do stage3 and update the tree
            let root = self.root();
            let new_nodes = set_leaf_stage3(keys_and_values, root, &mut combined_nodes);
            new_nodes.into_iter().for_each(|(prefix, node)| {
                self.0.insert(prefix, node);
            });

            // Return the new root hash and inclusion proof
            let new_root = self.root().unwrap();
            let proof = compute_inclusion_proof_after_single_set_leaf_stage3(
                **keys.last().unwrap(),
                new_root,
                &combined_nodes,
            );
            (new_root.1.hash, proof)
        }
    }

    // Tests that insert and insert_using_iterative match the reference implementation
    #[test]
    fn insertion() {
        let mut rng = rand::rng();

        let mut tree = InMemoryTree::default();
        // This is the tree we will use insert_using_iterative on
        let mut tree2 = InMemoryTree::default();

        // Create 100 leaves where each leaf has as 50% chance of having a key that's already been used
        let pct_old_keys = 0.5;
        let mut key_ctr = 0;
        let mut last_inclusion_proof = Vec::new();
        let mut all_leaves = Vec::new();

        // We will need deduped versions of our leaves so we can use the reference implementation
        let mut all_leaves_deduped: Vec<([u8; 32], [u8; 32])>;
        // We will also need those deduped leaves converted to interior nodes for the reference implementation
        let mut deduped_interior_nodes: Vec<(Bitstring, InteriorNode)>;

        // Add 10 new leaves 50 times. Each time, check the root and the final insertion proof
        // against the reference
        for _ in 0..50 {
            let new_leaves: Vec<([u8; 32], [u8; 32])> = (0..10)
                .map(|_| {
                    // Some pct of the time we will use a key that's already been used
                    if key_ctr > 0 && rng.random::<f64>() < pct_old_keys {
                        let old_key_num = rng.random_range(0..key_ctr);
                        gen_key_and_value(&mut rng, old_key_num)
                    } else {
                        // Otherwise make a new key and update the counter
                        let new_key_num = key_ctr;
                        key_ctr += 1;
                        gen_key_and_value(&mut rng, new_key_num)
                    }
                })
                .collect();
            all_leaves.extend(&new_leaves);

            // Update our deduped structures
            all_leaves_deduped = BTreeMap::from_iter(all_leaves.clone())
                .iter()
                .map(|(k, v)| (*k, *v))
                .collect();
            deduped_interior_nodes = all_leaves_deduped
                .iter()
                .map(|(k, v)| leaf_to_interior(*k, *v))
                .collect();

            // Insert all the new leaves one by one and collect their inclusion proofs
            for (key, value) in &new_leaves {
                // Do an insert and insert_using_iterative. They should produce the same inclusion
                // proof always
                last_inclusion_proof = tree.insert(*key, *value);
                assert_eq!(
                    last_inclusion_proof,
                    tree2.insert_using_iterative(*key, *value)
                );
            }
            let computed_root_hash = tree.root().unwrap().1.hash;
            // Also make sure the hash agrees when using insert_using_iterative
            assert_eq!(computed_root_hash, tree2.root().unwrap().1.hash);

            // Check that the inclusion proof of the last insertion matches the reference
            let (expected_inclusion_proof, expected_root_hash) = {
                let idx_of_last_inserted_key = all_leaves_deduped
                    .iter()
                    .position(|(k, _)| *k == new_leaves.last().unwrap().0)
                    .expect("Last inserted key should exist in deduped leaves");
                reference_inclusion_proof_and_root(idx_of_last_inserted_key, deduped_interior_nodes)
            };

            assert_eq!(last_inclusion_proof, expected_inclusion_proof);
            assert_eq!(computed_root_hash, expected_root_hash);
            assert!(verify_inclusion_proof(
                new_leaves.last().unwrap().0,
                new_leaves.last().unwrap().1,
                computed_root_hash,
                &last_inclusion_proof
            ));
        }
    }

    // Tests batch_insert against insert. Also tests batch_insert_using_iterative against batch_insert
    #[test]
    fn batch_insertion() {
        let mut rng = rand::rng();

        let mut tree = InMemoryTree::default();
        // This tree is for use with batch_insert_using_iterative
        let mut tree2 = InMemoryTree::default();

        // Do a batch insert of 100 random elements
        let leaves: Vec<([u8; 32], [u8; 32])> =
            (0..100).map(|_| (rng.random(), rng.random())).collect();
        let (computed_root_hash, computed_proof) = tree.batch_insert(&leaves);
        // Check batch_insert_using_iterative against batch_insert
        assert_eq!(computed_proof, tree2.batch_insert_using_iterative(&leaves));
        assert_eq!(computed_root_hash, tree2.root().unwrap().1.hash);

        // Now do 100 single inserts
        let mut tree2 = InMemoryTree::default();
        let mut expected_proof = Vec::new();
        for (key, value) in &leaves {
            expected_proof = tree2.insert(*key, *value);
        }
        let expected_root_hash = tree2.root().unwrap().1.hash;

        // The final root from the single inserts above should be the same as the root resulting
        // from batch inserts
        assert_eq!(computed_root_hash, expected_root_hash);
        // Ditto the inclusion proof for the final leaf
        assert_eq!(computed_proof, expected_proof);
    }

    // Tests insertion of same key into an empty tree, twice in a row
    #[test]
    fn insert_twice() {
        let mut tree = InMemoryTree::default();
        let key = [0u8; 32];
        let value1 = [1u8; 32];
        let value2 = [2u8; 32];

        tree.insert(key, value1);
        tree.insert(key, value2);
    }
}
