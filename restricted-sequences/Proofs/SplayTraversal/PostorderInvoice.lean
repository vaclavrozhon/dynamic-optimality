import SplayTraversal.PostorderPartition

/-! Every true query date is counted exactly once even when different record
batches are interleaved in the actual operation word. -/
namespace SplayTraversal.Physical.Postorder.Schedule
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat} {w:Fin n→Nat} (S:Schedule w)

theorem step_injective (r:Fin n) : Function.Injective (S.stepDate r) := by
  intro a b eq
  have v:=congrArg w eq
  rw [S.step_value,S.step_value] at v
  apply Fin.ext
  have:=a.isLt;have:=b.isLt
  omega

theorem step_onto {i r:Fin n} (cell:S.batch i=r) :
    ∃j:Fin (w r+1-low w r), S.stepDate r j=i := by
  have a:=cell ▸ S.batch_bounds i
  let j:Fin (w r+1-low w r):=⟨w r-w i,by omega⟩
  exact ⟨j,S.injective (by rw [S.step_value];change w r-(w r-w i)=w i;omega)⟩

theorem step_invoice (fee:Fin n→Nat) (r:Fin n) (rec:Record w r) :
    (∑j:Fin (w r+1-low w r),fee (S.stepDate r j)) =
      ∑i∈univ.filter (fun i=>S.batch i=r),fee i := by
  apply sum_bij (fun j _=>S.stepDate r j)
  · exact fun j _=>mem_filter.mpr ⟨mem_univ _,S.step_batch rec j⟩
  · exact fun _ _ _ _ eq=>S.step_injective r eq
  · intro i im
    obtain ⟨j,eq⟩:=S.step_onto (mem_filter.mp im).2
    exact ⟨j,mem_univ _,eq⟩
  · exact fun _ _=>rfl

theorem batch_invoice (fee:Fin n→Nat) :
    (∑r∈records w,∑j:Fin (w r+1-low w r),fee (S.stepDate r j)) = ∑i:Fin n,fee i := by
  have cover (i:Fin n) (_:i∈(univ:Finset (Fin n))) : S.batch i∈records w :=
    mem_filter.mpr ⟨mem_univ _,S.batch_record i⟩
  calc
    _ = ∑r∈records w,∑i∈univ.filter (fun i=>S.batch i=r),fee i := by
      apply sum_congr rfl
      exact fun r hr=>S.step_invoice fee r (mem_filter.mp hr).2
    _ = _ := sum_fiberwise_of_maps_to cover fee

end
end SplayTraversal.Physical.Postorder.Schedule
#print axioms SplayTraversal.Physical.Postorder.Schedule.batch_invoice
