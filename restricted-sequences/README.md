# Deque, traversal, and split bounds for Splay and Greedy

The six results give absolute linear bounds from a prescribed initial binary search tree. Let `n` denote its number of keys and `m` the number of operations. A **preorder traversal** requests a second tree's root, then recursively its left and right subtrees. Both trees contain the same keys. A **split** serves a present key in a chosen component, removes that key, and keeps both ordered children for subsequent operations. A deque operation inserts or removes the minimum or maximum. Each bound holds with a constant independent of the initial tree and operation word.

| Workload | Ordinary bottom-up Splay | Geometric Greedy |
| --- | --- | --- |
| Deque | Rotations are `O(n + m)`. The same estimate holds for path visits. [Rotation theorem](Proofs/Splay/VerifyPublicLinear.lean) · [Path-visit theorem](Proofs/Splay/LinearDeque.lean) | The number of touched key–time points is `O(n + m)` for every legal word of labelled endpoint updates. [Initial tree and execution](Proofs/Geometry/InitialTree.lean) · [Point count for every matching trace](Proofs/Geometry/GeneralLinear.lean) |
| Preorder searches | Rotations plus requests are `O(n)` when the second tree's preorder is searched in the first. [Statement](Proofs/TraversalPublic/SplaySpecification.lean) · [Proof](Proofs/TraversalPublic/SplayCheck.lean) | The number of touched key–time points is between `n` and `C n`. Every request uses the full initial key set. [Executable statement](Proofs/TraversalPublic/GreedySpecification.lean) · [Proof](Proofs/TraversalPublic/GreedyCheck.lean) |
| Splits | Rotations plus requests are `O(n)` for every finite sequence of splits, including interleavings of the surviving components. [Statement](Proofs/TraversalPublic/SplitSpecification.lean) · [Proof](Proofs/SplaySplit/PublicRank.lean) | The number of touched points lies between `m` and `C n` for every finite split run. Each component inherits the heights produced by its parent's actual geometric row. [Statement](Proofs/TraversalPublic/GreedySplitSpecification.lean) · [Proof](Proofs/TraversalPublic/GreedySplitCheck.lean) |

The Splay statements quantify over linearly ordered key types. Their implementations use the textbook bottom-up algorithm supplied by AlgoLib and the deque definitions of Mirrokni, Woodruff, Yingchareonthawornchai, and Zuzic. Greedy uses integer key labels. It selects visible keys using the heights from before each row, then stamps the selected keys simultaneously. Its prescribed initial heights encode the depths in the supplied search tree. The [six public declarations](Proofs/RestrictedSequences.lean) link these conventions to the individual proofs.

## Reproduce the checks

Run the following commands from this directory with Git, Python 3 and elan installed.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get Mathlib
python3 check.py
```

The checker builds the six exports, confirms that their combined imports cover every local proof module, and checks each local declaration's transitive logical dependencies. The audit accepts `propext`, `Classical.choice`, and `Quot.sound`. The repository-level command `make audit` checks both the main development and this package.

The original proof sources use Lean 4.35.0 and the [pinned MWYZ development](https://github.com/sorrachai/SplayTree-Deque-Ordinal-Inverse-Ackermann-Bound/tree/2b2f0717970247de244c28256b667bbf050c8fed). Its Lake dependencies include the corresponding AlgoLib and Mathlib versions. The package has its own [dependency manifest](lake-manifest.json) so both it and the repository's existing Lean 4.32.1 development can be rebuilt with their verified definitions.
