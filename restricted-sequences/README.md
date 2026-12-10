# Deque, traversal, and split bounds for Splay and Greedy

The six results give absolute linear bounds from a prescribed initial binary search tree. Let `n` denote its number of keys and `m` the number of operations. A **preorder traversal** requests a second tree's root, then recursively its left and right subtrees. Both trees contain the same keys. A **split** serves a present key in a chosen component, removes that key, and keeps both ordered children for subsequent operations. A deque operation inserts or removes the minimum or maximum. Each bound holds with a constant independent of the initial tree and operation word.

| Workload | Ordinary bottom-up Splay | Geometric Greedy |
| --- | --- | --- |
| Deque | Rotations are `O(n + m)`. The same estimate holds for path visits. [Rotation theorem](Proofs/Splay/VerifyPublicLinear.lean) · [Path-visit theorem](Proofs/Splay/LinearDeque.lean) | The number of touched key–time points is `O(n + m)` for every legal word of labelled endpoint updates. [Initial tree and execution](Proofs/Geometry/InitialTree.lean) · [Point count for every matching trace](Proofs/Geometry/GeneralLinear.lean) |
| Preorder searches | Rotations plus requests are `O(n)` when the second tree's preorder is searched in the first. [Statement](Proofs/TraversalPublic/SplaySpecification.lean) · [Proof](Proofs/TraversalPublic/SplayCheck.lean) | The number of touched key–time points is between `n` and `C n`. Every request uses the full initial key set. [Executable statement](Proofs/TraversalPublic/GreedySpecification.lean) · [Proof](Proofs/TraversalPublic/GreedyCheck.lean) |
| Splits | Rotations plus requests are `O(n)` for every finite sequence of splits, including interleavings of the surviving components. [Statement](Proofs/TraversalPublic/SplitSpecification.lean) · [Proof](Proofs/SplaySplit/PublicRank.lean) | The number of touched points lies between `m` and `C n` for every finite split run. Each component inherits the heights produced by its parent's actual geometric row. [Statement](Proofs/TraversalPublic/GreedySplitSpecification.lean) · [Proof](Proofs/TraversalPublic/GreedySplitCheck.lean) |

The ordinary Splay statements quantify over linearly ordered key types. Their implementations use the textbook bottom-up algorithm supplied by AlgoLib and the deque definitions of Mirrokni, Woodruff, Yingchareonthawornchai, and Zuzic. Greedy uses integer key labels. It selects visible keys using the heights from before each row, then stamps the selected keys simultaneously. Its prescribed initial heights encode depths in the supplied search tree. The two proof indexes collect the [six primary declarations](Proofs/RestrictedSequences.lean) and [their extensions](Proofs/ExtendedRestrictedSequences.lean).

## Traversal variants

For a **sparse traversal**, the request tree may use any subset of the initial dictionary. Let `k` count the distinct nodes on the initial search paths from the root to those keys, including connecting ancestors. An empty request word has `k = 0`. An **oriented preorder** visits the root first and chooses independently at each node which complete child subtree to visit first. **Postorder** visits the left subtree, then the right subtree, then the root. Traversals preserve the dictionary. The table measures Splay rotations plus one unit per request and counts all geometric Greedy points. [Initial search-path union](Proofs/TraversalPublic/SparseSplaySpecification.lean) · [Oriented preorder](Proofs/TraversalPublic/MixedSplaySpecification.lean) · [Postorder](Proofs/TraversalPublic/PostorderSplaySpecification.lean)

| Request word | Ordinary bottom-up Splay | Geometric Greedy |
| --- | --- | --- |
| Sparse preorder | `k ≤ cost ≤ C k`. [Statement](Proofs/TraversalPublic/SparseSplaySpecification.lean) · [sparse_splay_traversal](Proofs/TraversalPublic/SparseSplayCheck.lean#L73) | `k ≤ cost ≤ C k`. [Statement](Proofs/TraversalPublic/GreedySpecification.lean#L55) · [greedy_sparse_traversal](Proofs/TraversalPublic/GreedyCheck.lean#L169) |
| Oriented preorder on the full dictionary | `n ≤ cost ≤ C n`. [Statement](Proofs/TraversalPublic/MixedSplaySpecification.lean) · [mixed_splay_traversal](Proofs/TraversalPublic/MixedSplayCheck.lean) | `n ≤ cost ≤ C n`. [Statement](Proofs/TraversalPublic/MixedGreedySpecification.lean#L9) · [mixed_greedy_traversal](Proofs/TraversalPublic/MixedGreedyCheck.lean#L61) |
| Sparse oriented preorder | `k ≤ cost ≤ C k`. [Statement](Proofs/TraversalPublic/MixedSparseSplaySpecification.lean) · [mixed_sparse_splay_traversal](Proofs/TraversalPublic/MixedSparseSplayCheck.lean) | `k ≤ cost ≤ C k`. [Statement](Proofs/TraversalPublic/MixedGreedySpecification.lean#L15) · [mixed_greedy_sparse_traversal](Proofs/TraversalPublic/MixedGreedyCheck.lean#L51) |

Greedy also takes any **contiguous window** of an oriented preorder. Execute the selected window starting from the supplied initial tree. Only the window's keys need belong to the dictionary. With `k` computed from those keys alone, the point count is between `k` and `C k`. [Window specification](Proofs/TraversalPublic/MixedGreedySpecification.lean#L22) · [mixed_greedy_window](Proofs/TraversalPublic/MixedGreedyCheck.lean#L30)

For **Splay postorder**, the full-dictionary cost is between `n` and `C n`. For a postorder on any subset, the cost is between `k` and `C k`. [Full postorder statement](Proofs/TraversalPublic/PostorderSplaySpecification.lean) · [postorder_splay_traversal](Proofs/TraversalPublic/PostorderSplayCheck.lean) · [Sparse postorder statement](Proofs/TraversalPublic/SparsePostorderSplaySpecification.lean) · [sparse_postorder_splay_traversal](Proofs/TraversalPublic/SparsePostorderSplayCheck.lean#L24)

## Split variants

- **Sparse Splay split.** On any legal chronological word of split requests, compute `k` from the paths to the requested keys in the single initial tree. Rotations plus requests are between `k` and `C k`, including when operations interleave the surviving components or stop early. [Split-word execution](Proofs/TraversalPublic/SplitWordSpecification.lean) · [Sparse split statement](Proofs/TraversalPublic/SparseSplitSpecification.lean) · [sparse_split](Proofs/SplaySplit/SparseTight.lean#L24)
- **Perturbed Splay split.** On natural-number keys, process the original search path from the accessed node upwards. At each step take either an ordinary two-edge Splay step or a single rotation. Let `R` count single rotations taken while another edge of that path remains. The final one-edge step on a row contributes zero to `R`. After each access remove the root and keep both children. Every such run satisfies `rotations + m ≤ C (n + R)`. [Path steps, budget and statement](Proofs/TraversalPublic/PerturbedSplitSpecification.lean) · [perturbed_splay_split](Proofs/SplaySplit/PerturbedPublic.lean#L108)

## Endpoint searches mixed with deque updates

A legal word may also request the current minimum or maximum and retain that key. For Splay, the search splays the endpoint to the root. Both total rotations and total path visits are `O(n + m)` for any mix of the four updates and two searches. For Greedy, an endpoint search stamps the selected keys and preserves the full active dictionary. Its number of marked key–time points over the six-operation word is `O(n + m)`. [Splay operations](Proofs/Splay/OrdinaryLooks.lean#L13) · [ordinary_looks_linear](Proofs/Splay/OrdinaryLooks.lean#L185) · [ordinary_look_visits_linear](Proofs/Splay/OrdinaryLooks.lean#L226) · [Greedy execution](Proofs/Geometry/LookHistory.lean#L84) · [endpoint_looks_from_tree](Proofs/Geometry/LookResult.lean#L23)

## Reproduce the checks

Run the following commands from this directory with Git, Python 3 and elan installed.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get Mathlib
python3 check.py
```

The checker builds the proof index, confirms that its imports cover every local proof module, and checks each local declaration's transitive logical dependencies. The audit accepts `propext`, `Classical.choice`, and `Quot.sound`. The repository-level command `make audit` checks both the main development and this package.

The original proof sources use Lean 4.35.0 and the [pinned MWYZ development](https://github.com/sorrachai/SplayTree-Deque-Ordinal-Inverse-Ackermann-Bound/tree/2b2f0717970247de244c28256b667bbf050c8fed). Its Lake dependencies include the corresponding AlgoLib and Mathlib versions. The package has its own [dependency manifest](lake-manifest.json) so both it and the repository's existing Lean 4.32.1 development can be rebuilt with their verified definitions.
