# Dynamic optimality in Lean

How much does an online binary search tree (BST) pay for access to the same keys as an optimal algorithm that knows the future? This repository gives competitive bounds for Splay, Greedy, Cha-Cha, and classical MultiSplay. It also gives absolute linear bounds for ordinary Splay and geometric Greedy on deque operations, preorder traversals, and destructive splits. Constant-factor dynamic optimality for arbitrary search sequences remains open.

[Competitive bounds](#what-is-proved) · [Deque, traversal, and split](#linear-bounds-for-deque-traversal-and-split-sequences) · [Further results](#further-bounds-and-structural-results) · [Build and audit](#build-and-check-the-proofs) · [Formalization map](FORMALIZATION.md)

## What is proved

For the competitive results, `n` is the number of keys and `X` is a finite sequence of successful searches. `OPT(X)` is the least cost of serving the whole sequence with a freely chosen initial tree, charging one per request and one per ordinary rotation. From **any supplied initial tree**, each algorithm costs at most `C · (OPT(X) + n) · factor(n)`. A single positive constant `C` works for every `n > 0`, tree, and sequence. The additive `n` pays for initialization once. [Definition of competitiveness](DynamicOptimality/Cost.lean) · [Public theorems in `DynamicOptimality.Results`](DynamicOptimalityResults.lean)

Write `L₀(n) = n` and `Lₖ₊₁(n) = ceil(log₂(max(2, Lₖ(n))))`. Thus `L₂` and `L₃` are the stabilized double and triple logarithms. The function `g` is the refined Splay factor defined immediately after the table.

| Algorithm | Competitive factor | Public Lean theorem |
| --- | --- | --- |
| Ordinary Splay | `L₂(n) · L₃(n)²` | `Results.splay` |
| Ordinary Splay, refined | `g(n)` | `Results.splay_refined` |
| Geometric Greedy | `L₂(n)` | `Results.greedy` |
| Cha-Cha | `L₃(n)` | `Results.chacha` |
| Cha-Cha with Splay auxiliary trees | `L₃(n)` | `Results.chacha_splay` |
| Classical MultiSplay | `L₃(n) · g(ceil(log₂(n+1)))` | `Results.multisplay` |

<a id="refined-splay-factor"></a>
The refined factor is `g(n) = L₂(n) · L₃(n) · E(24 · L₂(n))`. If `d(G)` counts the iterations of `G ↦ ceil(log₂(G))` needed to reach a value at most two, then `E(G) = (2^(20 · (d(G)+1)) · ((d(G)+1)!)²)²`, where `!` denotes factorial. The same explicit function controls Splay on MultiSplay's logarithmic-size components. [Definition of `g`](splay/formalization/Splay/Accounting/IteratedLogEGBound.lean) · [Definition of `E`](splay/formalization/Splay/Analysis/LayerEnvelope.lean)

## Linear bounds for deque, traversal, and split sequences

Here `n` is the initial number of keys and `m` the number of operations. Each bound holds from a prescribed initial BST. Splay performs ordinary bottom-up rotations. Greedy starts from the depths in the given tree and counts every touched **key–time point**, meaning one key touched on one operation. Each algorithm carries its state forward after every operation. [Public Lean entry point](restricted-sequences/Proofs/RestrictedSequences.lean) · [Definitions and individual proof sources](restricted-sequences/README.md)

| Workload | Ordinary Splay | Geometric Greedy |
| --- | --- | --- |
| **Deque.** Insert or remove a key at either end of the current ordered set. | `O(n + m)` rotations and path visits. [Rotations](restricted-sequences/Proofs/Splay/VerifyPublicLinear.lean) · [Visits](restricted-sequences/Proofs/Splay/LinearDeque.lean) | `O(n + m)` touched points for every legal sequence of labelled updates. [Proof](restricted-sequences/Proofs/Geometry/InitialTree.lean) |
| **Preorder traversal.** Search the root of another BST on the same keys, then its left and right subtrees recursively. | `O(n)` rotations plus requests. [Proof](restricted-sequences/Proofs/TraversalPublic/SplayCheck.lean) | Between `n` and `C n` touched points. [Proof](restricted-sequences/Proofs/TraversalPublic/GreedyCheck.lean) |
| **Destructive split.** Serve a present key in any surviving component, remove it, and keep both children. The sequence may stop early. | `O(n)` rotations plus requests over all components. [Proof](restricted-sequences/Proofs/TraversalPublic/SplitCheck.lean) | Between `m` and `C n` touched points. Each child inherits the updated heights in its range. [Proof](restricted-sequences/Proofs/TraversalPublic/GreedySplitCheck.lean) |

### Extensions of the linear bounds

For a requested word `w`, let `h` be the number of distinct nodes in the union of **initial** root-to-key search paths to the keys of `w`. Thus `h` includes connector keys even if they receive no request, and `h = 0` for an empty word. The sparse bounds below charge only this part of the initial dictionary. [Extended Lean entry point](restricted-sequences/Proofs/ExtendedRestrictedSequences.lean)

- **Sparse and locally oriented preorder, both algorithms.** The traversal tree may use any subset of the initial keys. At each node it may independently choose which entire child subtree to visit first. For either choice rule, including the usual left-first rule, total cost is between `h` and `C h`. [Splay](restricted-sequences/Proofs/TraversalPublic/MixedSparseSplayCheck.lean) · [Greedy](restricted-sequences/Proofs/TraversalPublic/MixedGreedyCheck.lean)
- **Contiguous preorder windows, Greedy.** Select any contiguous slice of a locally oriented preorder and run just that slice from the supplied initial tree. Only keys in the slice need to belong to the initial dictionary. Its cost is between `h` and `C h` for the slice's own paths. [Window theorem](restricted-sequences/Proofs/TraversalPublic/MixedGreedyCheck.lean)
- **Postorder, Splay.** Visit the left subtree, then the right subtree, then the root. Full postorder costs `Θ(n)` and sparse postorder costs `Θ(h)`. [Full theorem](restricted-sequences/Proofs/TraversalPublic/PostorderSplayCheck.lean) · [Sparse theorem](restricted-sequences/Proofs/TraversalPublic/SparsePostorderSplayCheck.lean)
- **Sparse and perturbed splits, Splay.** For any legal split word the ordinary cost lies between `h` and `C h`. Separately, on ordered natural-number keys, a split may take a single rotation while at least two ancestor frames remain, in place of a standard double step. With `R` such nonterminal singles in the run, rotations plus requests cost `O(n + R)`. [Sparse split](restricted-sequences/Proofs/TraversalPublic/SparseSplitCheck.lean) · [Perturbed split](restricted-sequences/Proofs/TraversalPublic/PerturbedSplitCheck.lean)
- **Six-action deque, both algorithms.** Mix the four endpoint updates with searches for the current minimum and maximum. A search keeps the key. For every legal mixture the total is `O(n + m)` for Splay rotations and path visits, and for Greedy touched points. [Splay](restricted-sequences/Proofs/Splay/OrdinaryLooks.lean) · [Greedy](restricted-sequences/Proofs/Geometry/LookResult.lean)

## Further bounds and structural results

### Algorithms and cost models

- <a id="splay-and-greedy"></a>**Splay and Greedy.** The competitive Splay bound counts requests and standard rotations. The geometric Greedy strategy produces its actual rows of touched keys online. A physical BST starting in any supplied tree simulates these rows at cost at most `381 · Greedy.cost + 387n`. The repository's `O(log log n)` competitive factor for Greedy improves on the related `2^{O(√(log log n))}` analysis of Guo et al. [Splay proof map](splay/formalization/COMPLETED_PROOF.md) · [Greedy proof map](greedy/formalization/README.txt) · [Physical simulation](DynamicOptimality/GeometricOnlineSimulation/GreedyInstance.lean) · [Related paper](#greedy2026)
- <a id="cha-cha"></a>**Cha-Cha.** One fixed deterministic online strategy works from every initial tree. It charges initial search depth plus one and its ordinary rotations, with free computation and classical choices based on the current state and request. The auxiliary-Splay variant uses padded bookkeeping for arbitrary universe sizes and projects its rotations onto the original keys. [Source manuscript](#chacha2026) · [Proof guide](docs/chacha-proof-guide/guide.pdf) · [Auxiliary-Splay theorem](chacha/lean/ChaCha/Paper20261030/SplayAuxiliaryAll.lean) · [Manuscript repairs](chacha/lean/PROOF_REPAIRS_2026_10_30.md)
- <a id="classical-multisplay"></a>**Classical MultiSplay.** The proof constructs the comparison execution for the classical bottom-up switch order, including the final switch. Its generic form applies to any monotone factor satisfying `AdmissibleForestFactor`, which controls persistent Splay searches, splits, and joins. The refined factor `g` satisfies that condition. [Original algorithm](#multisplay2006) · [Composition guide](multisplay/COMPOSED_BOUND.txt) · [Proof and generic theorem](multisplay/lean/MultiSplay/CompetitiveLogHeight.lean)
- <a id="model-and-scope"></a>**Equivalent BST models.** Root serving, search and rotations, an adjacent pointer, rearrangement of a connected rooted subtree, and geometric touches transfer to one another with cost factor at most `481` for free initial trees. Rooted-subtree and geometric executions realize identical costs. The library also provides online conversions, including a single physical simulator that handles every prefix from every initial tree. [Five-model statements](DynamicOptimality/BSTModels.lean) · [Model guide](docs/BST_MODELS.txt) · [Online simulation](docs/geometric-online-simulation.txt)

### Lower bounds and structure of search sequences

- <a id="separating-lower-bound-counters"></a><a id="an-entropy-sensitive-lower-bound"></a>**Lower-bound counters.** For an explicit repeated bit-reversal family, the robust rectangle count exceeds the sequence length plus primary- and depth-reference alternations by a factor `Θ(L₃(n))`. A separate counter using a frequency-dependent reference obeys `F_res(X) ≤ 519 · OPT(X)` on every ordering. For a uniformly random ordering with fixed frequencies `pₓ`, its expectation is at least `m(1 + H)/(2 log₂ 3)`, where `H = −Σₓ pₓ log₂ pₓ` is the frequency entropy in bits. [Separation](docs/separation-formalization-notes.txt) · [Entropy bound](docs/entropy-residual.txt)
- <a id="interleaved-walks-on-ordered-subsets"></a>**Interleaved walks.** If `k` walks on ordered subsets stay put or move to an adjacent key of their own subset, any interleaving of `m` steps has `OPT ≤ 292864 · m · (1 + floor(log₂(k+1)))²`. The subsets may overlap. [Theorem](DynamicOptimalityResults.lean) · [Walks and physical simulation](docs/colored-walks.txt)
- <a id="funnel-bounds-under-shuffling-and-decomposition"></a>**Funnel bounds.** The funnel counts changes of side among earlier requests visible from each request through empty rectangles. For an interleaving `W` of words `X,Y`, `F(W) + |W| ≤ 360639 · (OPT(X) + OPT(Y))`. Partitioning ranks into consecutive intervals gives `F(W) ≤ F(template) + Σᵢ F(partᵢ) + 9|W|`, where the template records interval labels and each part is the word within its interval. Deleting requests gives `F(subsequence) ≤ 4F(W) + 8|W|`. [Shuffle](DynamicOptimality/Funnel/ShuffleOPT.lean) · [Interval decomposition](DynamicOptimality/Funnel/ConvexComposition.lean) · [Approximate monotonicity](#levytarjan2022)
- <a id="structural-tools-and-counterexamples"></a>**Tree structure.** Closing a geometric row of `r > 0` keys under nearest common ancestors in a fixed reference tree preserves the rectangle condition and leaves at most `2r−1` keys. A separate comparison attains `O(OPT+n)` cost with logarithmic intermediate height and rotations at depth at most one. Two explicit counterexamples identify limitations of interval restriction and of a proposed classical MultiSplay potential argument. [Reference closure](docs/reference-closure.txt) · [Log-height normal form](splay/formalization/Splay/Accounting/LogHeightNormalForm.lean) · [MultiSplay obstructions](docs/multisplay-obstructions.txt)

## Explore the proofs

The interactive graph shows modules and declarations of the shared-model development. Each edge is a direct proof dependency. The formalization map gives the theorem hypotheses, the original sources, and the route to each public result. [Interactive proof graph](https://vaclavrozhon.github.io/dynamic-optimality/proof-atlas.html) · [Offline graph and rebuild guide](docs/DEPENDENCY_GRAPH.md) · [Formalization map](FORMALIZATION.md) · [Project website](https://vaclavrozhon.github.io/dynamic-optimality/)

## Build and check the proofs

A fresh build requires Git, Python 3, and the Lean toolchain manager. [Install elan](https://github.com/leanprover/elan)

```sh
git clone https://github.com/vaclavrozhon/dynamic-optimality.git
cd dynamic-optimality
elan toolchain install leanprover/lean4:v4.32.1
elan toolchain install leanprover/lean4:v4.35.0
lake exe cache get
(cd restricted-sequences && lake exe cache get Mathlib)
make audit
```

`make audit-root` checks the shared-model project on Lean 4.32.1. `make audit-restricted` checks the restricted-sequence project on Lean 4.35.0, including the pinned MWYZ and AlgoLib definitions used by its Splay statements. `make audit` runs both in sequence. The audits build their registered local modules and check the logical dependencies of local declarations, including private ones. The accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`. Run one build or audit at a time. [Main audit](tools/audit.py) · [Restricted-sequence reproduction instructions](restricted-sequences/README.md#reproduce-the-checks)

The shared-model snapshot of **2 November 2026** passed with 2,507 modules, 69,472 declarations and 406 explicit endpoint diagnostics. Its verification record and source hashes identify the snapshot for those counts. [Verification record](docs/verification-additional-2026-11-02.txt) · [Source hashes](docs/snapshots/2026-11-02.additional.sources.sha256) · [Semantic review](docs/additional-review-2026-11-02.txt) · [GitHub Actions](https://github.com/vaclavrozhon/dynamic-optimality/actions/workflows/lean.yml)

## Citing the formalization

The BibTeX entry identifies an immutable source snapshot. Bibliographic entries for the papers below are available separately. [CITATION.bib](CITATION.bib) · [Paper references](docs/references.bib)

## References

<a id="splay2026"></a>
**Splay analysis.** Petr Chmel, Bernhard Haeupler, Richard Hladík, Michal Koucký, Antti Roeyskoe, Václav Rozhoň, Ondřej Sladký, and Robert E. Tarjan. *Splay trees are almost dynamically optimal*. 2026. [arXiv:2607.18498](https://arxiv.org/abs/2607.18498).

<a id="chacha2026"></a>
**Cha-Cha analysis.** Daniel Čech, Bernhard Haeupler, Antti Roeyskoe, Václav Rozhoň, Robert E. Tarjan, and Sorrachai Yingchareonthawornchai. *Dynamic Optimality to within O(log log log n)*. Unpublished manuscript, 2026. **Public version forthcoming.**

<a id="greedy2026"></a>
**Related Greedy analysis.** Yuhao Guo, Seth Pettie, Daniel Skora, and Chengzhang Wan. *The Greedy Binary Search Tree is Non-trivially Competitive*. 2026. [arXiv:2608.04410](https://arxiv.org/abs/2608.04410).

<a id="multisplay2006"></a>
**Classical MultiSplay.** Chengwen Chris Wang, Jonathan Derryberry, and Daniel Dominic Sleator. *O(log log n)-Competitive Dynamic Binary Search Trees*. SODA 2006, pp. 374–383. [Paper](https://www.cs.cmu.edu/~jonderry/multi-splay.pdf).

<a id="geometry2009"></a>
**Geometric BST model.** Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane, and Mihai Pătraşcu. *The Geometry of Binary Search Trees*. SODA 2009, pp. 496–505. [Paper and publication details](https://erikdemaine.org/papers/BST_SODA2009/).

<a id="levytarjan2022"></a>
**Approximate monotonicity of the funnel bound.** Caleb C. Levy and Robert E. Tarjan. *A Foundation for Proving Splay is Dynamically Optimal*. arXiv:1907.06310, version 3, 2022, Section 7. [Manuscript](https://arxiv.org/abs/1907.06310v3).

<a id="multifinger2018"></a>
**Simulation of multiple fingers.** Parinya Chalermsook, Mayank Goswami, László Kozma, Kurt Mehlhorn, and Thatchaphol Saranurak. *Multi-Finger Binary Search Trees*. ISAAC 2018, LIPIcs 123, pp. 55:1–55:26. [Paper and publication details](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2018.55).

**Tango trees.** Erik D. Demaine, Dion Harmon, John Iacono, and Mihai Pătraşcu. *Dynamic Optimality—Almost*. SIAM Journal on Computing 37(1), 2007, pp. 240–251. [Paper and publication details](https://erikdemaine.org/papers/Tango_SICOMP/).

**Original Splay algorithm.** Daniel Dominic Sleator and Robert Endre Tarjan. *Self-Adjusting Binary Search Trees*. Journal of the ACM 32(3), 1985, pp. 652–686. [Paper](https://www.cs.cmu.edu/~sleator/papers/Self-Adjusting.htm).

## Source history

The repository began with a shared-workspace snapshot on 1 November 2026 and includes subsequent developments. The original Splay Git history remains available separately. A license for this repository has yet to be selected. [Provenance](docs/PROVENANCE.txt) · [Original Splay repository](https://github.com/vaclavrozhon/splay)
