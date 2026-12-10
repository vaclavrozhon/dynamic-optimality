import RestrictedSequences
import Splay.OrdinaryLooks
import Geometry.LookResult
import TraversalPublic.SparseSplayCheck
import TraversalPublic.MixedSplayCheck
import TraversalPublic.MixedSparseSplayCheck
import TraversalPublic.MixedGreedyCheck
import TraversalPublic.PostorderSplayCheck
import TraversalPublic.SparsePostorderSplayCheck
import TraversalPublic.SparseSplitCheck
import TraversalPublic.PerturbedSplitCheck
import TraversalPublic.GreedySplitPermutation

/-! Extensions of the six classical restricted-sequence bounds. See the package
README for the initial search-path union and the nonterminal single-rotation count. -/

#print axioms DequeSplay.Looks.ordinary_look_visits_linear
#print axioms DequeLooks.endpoint_looks_from_tree
#print axioms TraversalReview.sparse_splay_traversal
#print axioms TraversalReview.greedy_sparse_traversal
#print axioms TraversalReview.mixed_splay_traversal
#print axioms TraversalReview.mixed_greedy_traversal
#print axioms TraversalReview.mixed_sparse_splay_traversal
#print axioms TraversalReview.mixed_greedy_sparse_traversal
#print axioms TraversalReview.mixed_greedy_window
#print axioms TraversalReview.postorder_splay_traversal
#print axioms TraversalReview.sparse_postorder_splay_traversal
#print axioms TraversalReview.sparse_split
#print axioms TraversalReview.perturbed_splay_split
#print axioms TraversalReview.GreedySplit.every_permutation
