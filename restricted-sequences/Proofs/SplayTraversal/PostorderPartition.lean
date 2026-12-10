import SplayTraversal.PostorderBatches
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

namespace SplayTraversal.Physical.Postorder.Schedule
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat} {w:Fin n → Nat} (S:Schedule w)

theorem batch_image (r:Fin n) (rec:Record w r) :
    (univ.filter (fun i=>S.batch i=r)).image w=Ico (low w r) (w r+1) := by
  ext y
  constructor
  · rintro h
    obtain ⟨i,im,rfl⟩:=mem_image.mp h
    have b:=(S.batch_iff i r rec).1 (mem_filter.mp im).2
    exact mem_Ico.mpr ⟨b.1,Nat.lt_succ_of_le b.2⟩
  · intro h
    obtain ⟨a,b⟩:=mem_Ico.mp h
    obtain ⟨i,wi⟩:=S.onto y ((Nat.le_of_lt_succ b).trans_lt (S.bounded r))
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(S.batch_iff i r rec).2 (wi ▸ ⟨a,Nat.le_of_lt_succ b⟩)⟩,wi⟩

theorem batch_size (r:Fin n) (rec:Record w r) :
    (univ.filter (fun i=>S.batch i=r)).card=w r+1-low w r := by
  rw [←card_image_of_injective _ S.injective,S.batch_image r rec,Nat.card_Ico]

include S in
theorem batch_total :
    ∑r ∈ records w,(w r+1-low w r) = n := by
  have cover (i:Fin n) (_:i ∈ (univ:Finset (Fin n))) : S.batch i ∈ records w :=
    mem_filter.mpr ⟨mem_univ _,S.batch_record i⟩
  have partition:=sum_fiberwise_of_maps_to (s:=univ) (t:=records w) (g:=S.batch)
    cover (fun _:Fin n=>1 : Fin n → Nat)
  calc
    _ = ∑r ∈ records w,(univ.filter (fun i=>S.batch i=r)).card := by
      apply sum_congr rfl;intro r hr;exact (S.batch_size r (mem_filter.mp hr).2).symm
    _ = n := by simpa using partition

/-- The true date of the jth max-deletion key in one disjoint batch. -/
def stepDate (r:Fin n) (j:Fin (w r+1-low w r)) : Fin n :=
  S.date (w r-j.val) ((Nat.sub_le ..).trans_lt (S.bounded r))

theorem step_value (r:Fin n) (j:Fin (w r+1-low w r)) :
    w (S.stepDate r j) = w r-j.val := S.value_date .. 

theorem step_batch {r:Fin n} (rec:Record w r) (j:Fin (w r+1-low w r)) :
    S.batch (S.stepDate r j)=r := by
  apply (S.batch_iff _ _ rec).2
  rw [S.step_value]
  have:=j.isLt
  omega

theorem step_down {r:Fin n} (rec:Record w r) {j k:Fin (w r+1-low w r)} (step:j.val+1=k.val) :
    S.stepDate r j < S.stepDate r k ∧
      ∀t,S.stepDate r j < t → t < S.stepDate r k → w r < w t := by
  have hj:=S.step_value r j
  have hk:=S.step_value r k
  have kj:=k.isLt
  have jump : w (S.stepDate r j)=w (S.stepDate r k)+1 := by omega
  have nz : S.stepDate r k ≠ S.batch (S.stepDate r k) := by
    rw [S.step_batch rec]
    intro eq
    have e:=congrArg w eq;omega
  obtain ⟨p,wp,_,prior,gap⟩:=S.batch_predecessor nz
  have eq : S.stepDate r j=p:=S.injective (jump.trans wp.symm)
  rw [eq]
  rw [S.step_batch rec] at gap
  exact ⟨prior,gap⟩

theorem step_zero {r : Fin n} {z : Fin (w r+1-low w r)} (hz:z.val=0) : S.stepDate r z=r :=
  S.injective (by rw [S.step_value,hz,Nat.sub_zero])

end
end SplayTraversal.Physical.Postorder.Schedule
#print axioms SplayTraversal.Physical.Postorder.Schedule.batch_total
