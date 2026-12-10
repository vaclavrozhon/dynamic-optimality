import SplayTraversal.PostorderSparseBatchSum
import SplayTraversal.PostorderSparseOld
import SplayTraversal.PostorderEnvelopeSum

/-! Postorder sequences on a subset of a dictionary. Physical rank gaps can
contain arbitrarily many unrequested keys. The bound counts only the union
of the original search paths to the requested dictionary names. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset
open SplayTraversal.Sparse (footprint)
noncomputable section

theorem physical_names {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat) (bst:T.IsBST)
    (has:∀i,w i∈T) : Mixed.names T w=footprint T (List.ofFn w) := by
  ext y
  constructor
  · intro ym
    obtain ⟨i,_,hit⟩:=mem_biUnion.1 ym
    obtain ⟨j,_,_,st⟩:=(static_footprint w bst has 0 (Fin.last n) y).1
      ⟨i,Nat.zero_le _,i.isLt,List.mem_toFinset.1 hit⟩
    exact mem_biUnion.2 ⟨w j,List.mem_toFinset.2 (List.mem_ofFn.2 ⟨j,rfl⟩),List.mem_toFinset.2 st⟩
  · intro ym
    obtain ⟨x,xm,hit⟩:=mem_biUnion.1 ym
    obtain ⟨i,rfl⟩:=List.mem_ofFn.1 (List.mem_toFinset.1 xm)
    obtain ⟨j,_,_,seen⟩:=(static_footprint w bst has 0 (Fin.last n) y).2
      ⟨i,Nat.zero_le _,i.isLt,List.mem_toFinset.1 hit⟩
    exact mem_biUnion.2 ⟨j,mem_univ _,List.mem_toFinset.2 seen⟩

private theorem lower_budget {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat) (L:Fin n→Nat) :
    (∑i,(lower T w i).card) ≤ (∑i,(belowFloor T w (L i) i).card) + ∑i,(aboveFloor T w (L i) i).card := by
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have sub : lower T w i ⊆ belowFloor T w (L i) i ∪ aboveFloor T w (L i) i := by
    intro y ym
    by_cases h:y<L i
    · exact mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 ym).1,h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨ym,Nat.le_of_not_gt h⟩)
  exact (card_le_card sub).trans (card_union_le ..)

theorem sparse_rank_linear : ∃C:Nat,0<C ∧ ∀{n:Nat}(T:BinaryTree Nat)(w:Fin n→Nat),
    T.IsBST → (∀i,w i∈T) → Function.Injective w → Avoid312 w →
    (∑i,(Mixed.path T w i).length)≤C*(footprint T (List.ofFn w)).card := by
  obtain ⟨A,interior⟩:=sparse_inside_sum
  obtain ⟨D,record⟩:=SplayTraversal.Physical.Record.envelope_linear
  refine ⟨22+22*A+D,by omega,?_⟩
  intro n T w bst has inj av
  obtain ⟨v,S,_,_,_,ordered⟩:=rank_schedule inj av
  let k:=(footprint T (List.ofFn w)).card
  have keys : (Mixed.names T w).card=k:=congrArg Finset.card (physical_names T w bst has)
  have allNamed : ∀x∈List.ofFn w,x∈T := by
    intro x xm;obtain ⟨i,rfl⟩:=List.mem_ofFn.1 xm;exact has i
  have count : n≤k:=by
    simpa [k] using SplayTraversal.Sparse.distinct_footprint T (List.ofFn w) bst allNamed
      (List.nodup_ofFn_ofInjective inj)
  let L:=fun i=>low w (S.batch i)
  have old10 : (∑i,(belowFloor T w (L i) i).card)≤10*k := by
    have bill:=sparse_old_sum S ordered bst has
    change (∑i,(belowFloor T w (L i) i).card)≤4*(Mixed.names T w).card+6*n at bill
    omega
  have current : (∑i,(aboveFloor T w (L i) i).card)≤A*(11*k) := by
    apply (interior T w v S ordered bst has).trans
    apply Nat.mul_le_mul_left
    change (Mixed.names T w).card+(∑i,(belowFloor T w (L i) i).card)≤11*k
    omega
  have lowTotal:=(lower_budget T w L).trans (Nat.add_le_add old10 current)
  have upper:=(exposed_envelope T w).trans (record T (List.ofFn w) bst allNamed)
  change (∑i,(exposedUpper T w i).card)≤D*k at upper
  have bill:=visit_reduction T w bst has av inj
  change _≤(22+22*A+D)*k
  calc
    _ ≤ _ := bill
    _ ≤ k+2*(10*k+A*(11*k))+D*k+k := by omega
    _ = _ := by ring

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.sparse_rank_linear
