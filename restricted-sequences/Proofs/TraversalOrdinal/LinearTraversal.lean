import Geometry.TraversalLossLinear
import TraversalOrdinal.LinearPublicSupport

/-! Linear ordinary geometric Greedy traversal for two concrete BSTs.
The query tree can contain any subset of the initial dictionary. -/
namespace GreedyTraversal
open BinaryTree SplayTree SplayPath DequeGeometry DequePathSearch
open DequeGeometry.GreedyStatic
noncomputable section

/-- The same coefficient works for all input trees, times and histories. -/
def coefficient : Nat := 2+6*Classical.choose DequeTraversal.Trace.generalized_linear

/-- All genuine histories at arbitrary times, even with a weak starting skyline. -/
theorem every_history (Q:BinaryTree Nat) (bst:Q.IsBST) {G:History} {keys:List Int}
    {t c:Nat} (valid:∀x∈Q.toKeyList,x<keys.length) (run:HistoryRun G keys t (preorder Q) c) :
    c ≤ 19*keys.length+coefficient*Q.num_nodes :=
  any_history_of_split (Classical.choose_spec DequeTraversal.Trace.generalized_linear) Q bst valid run

/-- Every genuine execution on arbitrary integer-labelled initial and
query BSTs, charging only the static ancestor closure of the requested keys. -/
theorem sparse_preorder (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (oq:Q.IsBST)
    (legal:∀x∈Q.toKeyList,x∈P.inorder) {G:History} {c:Nat}
    (initial:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height ((preorder Q).map P.inorder.idxOf) c) :
    c ≤ 19*(P.prune (preorder Q)).inorder.length+coefficient*Q.num_nodes :=
  support_of_split (Classical.choose_spec DequeTraversal.Trace.generalized_linear) P op Q oq legal initial run

/-- For a full preorder on the same sorted dictionary the total number
of new Greedy points is at most a universal constant times its size. -/
theorem traversal_conjecture (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (oq:Q.IsBST)
    (same:Q.toKeyList=P.inorder) {G:History} {c:Nat}
    (run:HistoryRun G P.inorder P.height ((preorder Q).map P.inorder.idxOf) c) :
    c ≤ (19+coefficient)*Q.num_nodes := by
  have full:=key_history_of_split (Classical.choose_spec DequeTraversal.Trace.generalized_linear)
    Q oq op (fun x xm=>same ▸ xm) run
  have size : P.inorder.length=Q.num_nodes := by rw [←same,num_nodes_eq_length_toKeyList]
  change c ≤ 19*P.inorder.length+coefficient*Q.num_nodes at full
  simpa only [size,add_mul] using full

/-- Existence with the actual starting tree, dictionary at every time,
and a nonrepeating list of exactly the geometric points that are charged. -/
theorem ordinary_execution (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (oq:Q.IsBST)
    (legal:∀x∈Q.toKeyList,x∈P.inorder) :
    ∃G c,∃pts:List (Nat×Int),SamePast P.height P.initialHistory G ∧
      HistoryRun G P.inorder P.height ((preorder Q).map P.inorder.idxOf) c ∧
      (∀j,P.height ≤ j → j ≤ P.height+Q.num_nodes → Dictionary G j P.inorder) ∧
      pts.Nodup ∧ pts.length=c ∧
      c ≤ 19*(P.prune (preorder Q)).inorder.length+coefficient*Q.num_nodes ∧
      ∀j z,(j,z)∈pts ↔ P.height≤j ∧ j<P.height+Q.num_nodes ∧ G.mark z j :=
  witness_of_split (Classical.choose_spec DequeTraversal.Trace.generalized_linear) P op Q oq legal

end
end GreedyTraversal
#print axioms GreedyTraversal.traversal_conjecture
#print axioms GreedyTraversal.sparse_preorder
#print axioms GreedyTraversal.every_history
#print axioms GreedyTraversal.ordinary_execution
