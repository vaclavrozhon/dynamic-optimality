import SplayLaminar.SparseContacts
import SplayLaminar.SparseProjection
import SplayTraversal.SupportedExterior

/-! The sparse expansion uses a finite static footprint. Both boundary
frames and all terminal passive retirements are budgeted on this support. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayOrdinary SplayTree BinaryTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def support := staticSupport E.initial E.word

theorem seen_in_support (i : Fin E.dates) {y : Nat} (hit : y∈E.skeleton.sparseHits E.initial i) :
    y∈E.support := by
  obtain ⟨j,_,_,h⟩:=(static_footprint E.word E.initialBST E.present 0 (Fin.last E.dates) y).1
    ⟨i,Nat.zero_le _,i.isLt,hit⟩
  exact mem_biUnion.2 ⟨j,mem_univ _,List.mem_toFinset.2 h⟩

theorem outside_budget : (∑i : Fin E.dates,(outsideKeys E.initial E.word i).length)
    ≤ 3*E.support.card+4*E.dates := by
  let cap:= (univ : Finset (Fin E.dates)).sup E.word
  have high (i : Fin E.dates) : floorKey E.word i≤cap := (floor_le E.word (i:=i) le_rfl).trans (le_sup (mem_univ i))
  exact (supported_exterior E.word E.initialBST E.present E.skeleton.avoids231 E.skeleton.word_injective cap high).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (card_filter_le ..)) _)

theorem own_end_budget : (∑i : Fin E.dates,(E.support.filter (E.Own i)).card)≤E.support.card := by
  by_cases empty : E.dates=0
  · have typeEmpty : IsEmpty (Fin E.dates):=⟨fun i=>by have:=i.isLt;omega⟩
    simp
  · let pos : 0<E.dates:=Nat.pos_of_ne_zero empty
    have eq (i : Fin E.dates) : E.support.filter (E.Own i) = E.support.filter (fun y=>E.owner pos y=i) := by
      ext y
      simp only [mem_filter]
      apply and_congr_right
      intro _
      exact ⟨fun h=>E.own_unique (E.owner_spec pos y) h,fun h=>h ▸ E.owner_spec pos y⟩
    simp_rw [eq]
    rw [sum_card_fiberwise_eq_card_filter]
    simp

theorem partition_row (i : Fin E.dates) : (E.skeleton.sparseHits E.initial i).length=
    (E.names i).card+(outsideKeys E.initial E.word i).length := by
  let hit:=E.skeleton.sparseHits E.initial i
  let active:=fun y=>decide (InComponent E.word i y)
  have uniq:=visited_nodup (E.word i) (seq_bst E.initialBST E.word i.castSucc)
  have on : (E.names i).card=(hit.filter active).length:=List.toFinset_card_of_nodup (uniq.filter _)
  have native:=visited_native (seq_bst E.initialBST E.word i.castSucc)
    (seq_member (E.present i) E.word i.castSucc)
  have off : (hit.filter (fun y=>!active y)).length=(outsideKeys E.initial E.word i).length := by
    dsimp only [hit,Execution.sparseHits]
    rw [native]
    simp only [List.filter_append,List.length_append,List.filter_reverse,List.length_reverse]
    have self : InComponent E.word i (E.word i):=component_self i
    simp [active,self,outsideKeys]
  have each (l : List Nat) : l.length=(l.filter active).length+(l.filter (fun v=>!active v)).length := by
    induction l with
    | nil => rfl
    | cons k xs ih => cases eq:active k <;> simp [eq,ih] <;> omega
  change hit.length=_
  rw [on,←off]
  exact each hit

theorem partition : E.visits≤ (∑i : Fin E.dates,(E.names i).card) + (3*E.support.card+4*E.dates) := by
  unfold visits
  simp_rw [E.partition_row]
  rw [sum_add_distrib]
  exact Nat.add_le_add_left E.outside_budget _

#print axioms own_end_budget
#print axioms partition
end
end SplayLaminar.Preorder.PartialExecution
