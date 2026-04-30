// From the spec:
/*
    def Inclusion'(k, []):
        raise Error("Cannot prove inclusion in an empty list")

    def Inclusion'(1, [n1]):
        return ""

    // Precondition: 1 ≤ k ≤ N
    // Precondition: no two ni, nj have identical prefixes
    def Inclusion'(k, L = [n1, n2, ..., nN]):
        find indices i < j that maximizes r = Similarity(ni, nj) (note this is not nec unique)

        // Merge ni and nj into n', just like in MPT'
        let prefix' = ni.prefix[..r] || 0...0  // pad to 256 bits
        let children_hashes = if ni.prefix < nj.prefix: ni.hash || nj.hash, else: nj.hash || ni.hash
        let hash' = H(0x01 || r || prefix' || children_hashes)
        let n' = {prefix: prefix', prefix_len: r, hash: hash'}
        let L' equal L with the i-th element set to n' and the j-th element removed

        // If our target index is being merged, its new sibling is now part of the proof
        let proof_segment = if i == k || j == k:
                let h = if i == k: j, else: i // h is the sibling index
                let is_left = nk.prefix < nh.prefix
                (is_left as u8) || r || nh.hash
            else: ""

        // Similarly, compute the new target index
        let k' = if i == k || j == k:
                i // We merged ni and nj into n' at index i
            else if k < j:
                k
            else:
                k - 1

        // Recurse
        return proof_segment || Inclusion'(k', L')

Finally we define the top-level function that is given an index and a list of key-value pairs:

    // Precondition: 1 ≤ k ≤ len(L)
    def Inclusion(k, L):
        return Inclusion'(k, L.map(ToInterior))
*/

use serde::{Deserialize, Serialize};
use serde_with::{base64::Base64, serde_as};

use crate::{Hash, InteriorNode, Prefix, leaf_to_interior};

/// Returns the inclusion proof of a node at the given index in the list of nodes, as well as the root hash of the tree
fn inclusion_proof(idx: usize, mut nodes: Vec<(Prefix, InteriorNode)>) -> (Vec<u8>, Hash) {
    assert!(!nodes.is_empty(), "Cannot prove inclusion in an empty list");
    assert!(idx < nodes.len(), "Index out of bounds");

    // Base case of 1
    if nodes.len() == 1 {
        return (Vec::new(), nodes[0].1.hash);
    }

    // Get i < j that maximize similarity of the prefixes of nodes i and j
    // Stores score, i, j
    let mut max_similarity_winner: (u8, usize, usize) = (0, 0, 0);
    for i in 0..nodes.len() {
        for j in (i + 1)..nodes.len() {
            let similarity = nodes[i].0.similarity(&nodes[j].0);
            if similarity > max_similarity_winner.0 {
                max_similarity_winner = (similarity, i, j);
            }
        }
    }

    // Merge ni and nj
    let new_node = crate::compute_parent(
        &nodes[max_similarity_winner.1],
        &nodes[max_similarity_winner.2],
    );
    let new_prefix = nodes[max_similarity_winner.1]
        .0
        .common_prefix(&nodes[max_similarity_winner.2].0);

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
    let (rest_proof, root) = inclusion_proof(new_idx, nodes);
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
    // Read InteriorKats from a JSONL file ./waict-transparency-spec/merkle-patricia-tree-tests/mpt_inclusion_kats.jsonl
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
        let (proof, root) = inclusion_proof(kat.target_index, leaves_as_interior_nodes);

        assert_eq!(proof, kat.proof);
        assert_eq!(root, kat.root);
    }
}
