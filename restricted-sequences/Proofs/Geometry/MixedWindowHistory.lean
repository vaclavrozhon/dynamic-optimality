import Geometry.MixedDFSHistory
import TraversalOrdinal.LinearFootprint

/-! Transport an ordered-dictionary window estimate to the actual history on the
union of all requested initial search paths. Only keys in the window must be
present, even if the generating query tree has additional keys. -/
namespace GreedyTraversal.MixedDFS
open BinaryTree SplayTree DequeSplit DequeSplit.Mixed
open DequeGeometry DequeGeometry.GreedyStatic DequePathSearch
noncomputable section
open Classical

abbrev WindowPrice (α : Type) [LinearOrder α] (C : Nat) := ∀ (Q:BinaryTree α), Q.IsBST → ∀(dir:α→Bool)(i k:Nat)
  (keys:List α), keys.Pairwise (·<·) →
  (∀x∈((oriented Q dir).drop i).take k,x∈keys) → ∀(t:Int)(hs:List Int),
  hs.length=keys.length → Below t hs →
  searchCost t hs ((((oriented Q dir).drop i).take k).map keys.idxOf)≤C*keys.length

theorem window_history {α:Type} [LinearOrder α] {C} (price : WindowPrice α C) (Q:BinaryTree α) (oq:Q.IsBST)
    (dir:α→Bool) (i k:Nat) (keys:List α) (ord:keys.Pairwise (·<·))
    (legal:∀x∈((oriented Q dir).drop i).take k,x∈keys)
    {G:History} {physical:List Int} (dim:physical.length=keys.length) {t c:Nat}
    (run:HistoryRun G physical t ((((oriented Q dir).drop i).take k).map keys.idxOf) c) :
    c≤C*keys.length := by
  have below : Below (Int.ofNat (t+1)) (physical.map (value G t)) := by
    rintro v vm
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp vm
    have:=latest_le G t x
    change (latest G t x:Int)<((t+1:Nat):Int)
    omega
  have result:=price Q oq dir i k keys ord legal _ _ (by simpa using dim) below
  rwa [run.cost_eq] at result

theorem window_footprint_of_price {C} (price:WindowPrice Int C) (P:SearchTree) (op:P.Ordered)
    (Q:BinaryTree Int) (oq:Q.IsBST) (dir:Int→Bool) (i k:Nat)
    (legal:∀x∈((oriented Q dir).drop i).take k,x∈P.inorder)
    {G:History} {c:Nat} (past:SamePast P.height P.initialHistory G)
    (run:HistoryRun G P.inorder P.height ((((oriented Q dir).drop i).take k).map P.inorder.idxOf) c) :
    let sz:=(P.prune (((oriented Q dir).drop i).take k)).inorder.length
    sz≤c ∧ c≤C*sz := by
  let w:=((oriented Q dir).drop i).take k
  obtain ⟨_,small,b,_,sg,_,part,_,_⟩:=genuine_contraction P op w legal
  have pay:=window_history price Q oq dir i k _ (P.prune_ordered op w)
    (legal_pruned P op w legal) rfl part
  have same:=(actual_rows_agree P op w legal past run sg part).2
  have eq:=cost_eq_of_rows run part (by simp [w]) (fun d hd=>same d (by simpa [w] using hd))
  exact ⟨visited_support_lower P op w legal past run,eq ▸ pay⟩

theorem window_execution_of_price {C} (price:WindowPrice Int C) (P:SearchTree) (op:P.Ordered)
    (Q:BinaryTree Int) (oq:Q.IsBST) (dir:Int→Bool) (i k:Nat)
    (legal:∀x∈((oriented Q dir).drop i).take k,x∈P.inorder) :
    let w:=((oriented Q dir).drop i).take k
    let s:=(P.prune w).inorder.length
    ∃G c,∃pts:List (Nat×Int), SamePast P.height P.initialHistory G ∧
      HistoryRun G P.inorder P.height (w.map P.inorder.idxOf) c ∧
      (∀j,P.height≤j→j≤P.height+w.length→Dictionary G j P.inorder) ∧
      pts.Nodup ∧ pts.length=c ∧ s≤c ∧ c≤C*s ∧
      ∀j z,(j,z)∈pts ↔ P.height≤j ∧ j<P.height+w.length ∧ G.mark z j := by
  let w:=((oriented Q dir).drop i).take k
  have valid:∀j∈w.map P.inorder.idxOf,j<P.inorder.length := by
    intro j jm
    obtain ⟨x,xm,rfl⟩:=List.mem_map.mp jm
    exact List.idxOf_lt_length_of_mem (legal x xm)
  obtain ⟨G,c,past,run,dict⟩:=realize_searches P.initialHistory P.height P.inorder
    (P.initial_dictionary op) _ valid
  obtain ⟨pts,nd,len,marks⟩:=run.mark_cardinality
  obtain ⟨lo,hi⟩:=window_footprint_of_price price P op Q oq dir i k legal past run
  exact ⟨G,c,pts,past,run,by simpa [w] using dict,nd,len,lo,hi,by simpa [w] using marks⟩

end
end GreedyTraversal.MixedDFS
