import TraversalOrdinal.LinearTraversal
import Splay.PathClass

/-! The size of the union of the actual initial search paths is a tight
instance bound for every ordinary geometric Greedy partial preorder. -/
namespace GreedyTraversal
open BinaryTree SplayTree SplayPath DequeGeometry DequePathSearch DequeGeometry.GreedyStatic
noncomputable section
open Classical

/-- This direction holds for every successful search word, including repeats. -/
theorem visited_support_lower (P:SearchTree) (ord:P.Ordered) (xs:List Int)
    (legal:∀x∈xs,x∈P.inorder) {G:History} {c:Nat} (initial:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height (xs.map P.inorder.idxOf) c) :
    (P.prune xs).inorder.length ≤ c := by
  obtain ⟨pts,_,count,rows⟩:=run.mark_cardinality
  have inc : (P.prune xs).inorder ⊆ pts.map Prod.snd := by
    intro y ym
    obtain ⟨x,xm,path⟩:=(P.prune_mem xs y).mp ym
    obtain ⟨i,hi,hx⟩:=List.getElem_of_mem xm
    have at_i : word xs i=x := by simp [word,List.getElem?_eq_getElem hi,hx]
    obtain ⟨v,vt,seen⟩:=(native_support P ord xs legal initial run xs.length le_rfl y).mpr
      ⟨i,hi,at_i ▸ path⟩
    apply List.mem_map.mpr
    exact ⟨(P.height+v,y),(rows _ y).mpr ⟨by omega,by simp;omega,seen⟩,rfl⟩
  have nd: (P.prune xs).inorder.Nodup := (P.prune_ordered ord xs).imp Int.ne_of_lt
  simpa only [List.length_map,count] using nd.length_le_of_subset inc

/-- A complete comparison unifying empty, partial, and full preorders.
Both bounds use only the initial ancestor closure of the requested keys. -/
theorem exact_support_cost (P:SearchTree) (op:P.Ordered) (Q:BinaryTree Int) (oq:Q.IsBST)
    (legal:∀x∈Q.toKeyList,x∈P.inorder) {G:History} {c:Nat}
    (initial:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height ((preorder Q).map P.inorder.idxOf) c) :
    let k:=(P.prune (preorder Q)).inorder.length
    k≤c ∧ c≤(19+coefficient)*k := by
  let xs:=preorder Q
  have present : ∀x∈xs,x∈P.inorder := fun x xm=>legal x ((preorder_perm Q).mem_iff.mp xm)
  have each : Q.toKeyList ⊆ (P.prune xs).inorder := fun x xm=>
    legal_pruned P op xs present x ((preorder_perm Q).mem_iff.mpr xm)
  have nd:Q.toKeyList.Nodup:=((IsBST_iff_toKeyList_sorted _).mp oq).nodup
  have m:Q.num_nodes≤(P.prune xs).inorder.length:=by
    rw [num_nodes_eq_length_toKeyList]
    exact nd.length_le_of_subset each
  refine ⟨visited_support_lower P op xs present initial run,?_⟩
  have upper:=sparse_preorder P op Q oq legal initial run
  exact upper.trans (by rw [add_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_left coefficient m) _)

end
end GreedyTraversal
#print axioms GreedyTraversal.exact_support_cost
