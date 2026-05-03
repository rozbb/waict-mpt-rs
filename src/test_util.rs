use std::collections::{BTreeSet, HashSet};

use serde::{Deserialize, Serialize};
use serde_with::{base64::Base64, serde_as};

use crate::{Hash, InteriorNode, Prefix, leaf_to_interior};

/// Returns the root of the tree whose leaves and values are given by `keys_and_values`.  This is a
/// Rust translation of the spec's pseudocode. It is NOT efficient.  It is only used as a reference
/// for our optimized algorithms.
///
/// # Panics
/// Panics if there is a duplicate key
pub(crate) fn reference_root(keys_and_values: &[([u8; 32], [u8; 32])]) -> Hash {
    // If there are any duplciate keys, panic
    if keys_and_values.len()
        != keys_and_values
            .iter()
            .map(|(k, _)| k)
            .collect::<HashSet<_>>()
            .len()
    {
        panic!("Duplicate keys found");
    }

    // Convert to interior nodes and then just call reference_inclusion_proof_and_root
    let nodes = keys_and_values
        .iter()
        .map(|(key, value)| leaf_to_interior(*key, *value))
        .collect();
    reference_inclusion_proof_and_root(0, nodes).1
}

/// Returns the inclusion proof of a node at the given index in the list of nodes, as well as the
/// root hash of the tree. This is a Rust translation of the spec's pseudocode. It is NOT efficient.
/// It is only used as a reference for our optimized algorithms
///
/// # Panics
/// Panics if there is a duplicate prefix
pub(crate) fn reference_inclusion_proof_and_root(
    idx: usize,
    mut nodes: Vec<(Prefix, InteriorNode)>,
) -> (Vec<u8>, Hash) {
    // Check tree size and index range
    assert!(!nodes.is_empty(), "Cannot prove inclusion in an empty list");
    assert!(idx < nodes.len(), "Index out of bounds");
    // If there are any duplicate prefixes, panic
    if nodes.len() != nodes.iter().map(|(p, _)| p).collect::<HashSet<_>>().len() {
        panic!("Duplicate prefixes found");
    }

    // Base case of 1
    if nodes.len() == 1 {
        return (Vec::new(), nodes[0].1.hash);
    }

    // Get i < j that maximize similarity of the prefixes of nodes i and j
    // Stores score, i, j
    let mut max_similarity_winner: (u8, usize, usize) = (0, 0, 1);
    for i in 0..nodes.len() {
        for j in (i + 1)..nodes.len() {
            let similarity = nodes[i].0.similarity(&nodes[j].0);
            if similarity > max_similarity_winner.0 {
                max_similarity_winner = (similarity, i, j);
            }
        }
    }

    // Merge ni and nj
    let children = (
        (
            nodes[max_similarity_winner.1].0,
            nodes[max_similarity_winner.1].1.hash,
        ),
        (
            nodes[max_similarity_winner.2].0,
            nodes[max_similarity_winner.2].1.hash,
        ),
    );
    let (new_prefix, new_node) = crate::compute_parent(&children.0, &children.1);

    // Build the proof segment
    let proof_segment = if idx == max_similarity_winner.1 || idx == max_similarity_winner.2 {
        let sibling_idx = if max_similarity_winner.1 == idx {
            max_similarity_winner.2
        } else {
            max_similarity_winner.1
        };
        let is_left = nodes[idx].0 < nodes[sibling_idx].0;
        [
            &[(is_left as u8), max_similarity_winner.0][..],
            &nodes[sibling_idx].1.hash,
        ]
        .concat()
    } else {
        Vec::new()
    };

    // Replace ni with new_node, and remove nj in the list
    nodes[max_similarity_winner.1] = (new_prefix, new_node);
    nodes.remove(max_similarity_winner.2);

    // Compute the new target index
    let new_idx = if max_similarity_winner.1 == idx || max_similarity_winner.2 == idx {
        max_similarity_winner.1
    } else if idx < max_similarity_winner.2 {
        idx
    } else {
        idx - 1
    };

    // Recurse and prepend the proof segment
    let (rest_proof, root) = reference_inclusion_proof_and_root(new_idx, nodes);
    ([proof_segment, rest_proof].concat(), root)
}

#[serde_as]
#[derive(Serialize, Deserialize)]
struct InclusionKat {
    label: String,
    // Parse from JSON as base64-encoded hash
    #[serde_as(as = "Base64")]
    root: Hash,
    leaves: Vec<InclusionKatLeaf>,
    target_index: usize,
    // Parse from JSON as base64-encoded proof
    #[serde_as(as = "Base64")]
    proof: Vec<u8>,
}

#[serde_as]
#[derive(Serialize, Deserialize)]
struct InclusionKatLeaf {
    #[serde_as(as = "Base64")]
    key: [u8; 32],
    #[serde_as(as = "Base64")]
    value: [u8; 32],
}

fn get_inclusion_kats() -> Vec<InclusionKat> {
    let file = std::fs::File::open("./mpt_inclusion_kats.jsonl").unwrap();
    let reader = std::io::BufReader::new(file);
    let lines = std::io::BufRead::lines(reader);
    lines
        .map(|line| {
            let line = line.unwrap();
            serde_json::from_str::<InclusionKat>(&line).unwrap()
        })
        .collect()
}

#[test]
fn test_inclusion_kats() {
    let kats = get_inclusion_kats();
    for kat in kats {
        println!("Testing {}", kat.label);
        let leaves_as_interior_nodes: Vec<(Prefix, InteriorNode)> = kat
            .leaves
            .iter()
            .map(|leaf| leaf_to_interior(leaf.key, leaf.value))
            .collect();
        let (proof, root) =
            reference_inclusion_proof_and_root(kat.target_index, leaves_as_interior_nodes);

        assert_eq!(proof, kat.proof);
        assert_eq!(root, kat.root);
    }
}
