import SplayLaminar.ShortInvoice
import Splay.PassiveAllExits

/-! The terminal column bound splits each actual step by membership in its
physical donor's release. It needs the weighted sum on the particular
external list, without a maximal allowance for a single deletion. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget Relaxed.Trace
open Finset
noncomputable section

def armReleases {q : ℕ} (H : Relaxed.Trace q) :=
  (List.range H.n).map (Cohort.paidRelease H)
def externalFee {q : ℕ} (H : Relaxed.Trace q) (h : ℕ→ℕ) :=
  bill ((Cohort.paidExternal H).map OwnerStep.old) h
def ordinaryFee {q : ℕ} (H : Relaxed.Trace q) (h : ℕ→ℕ) :=
  bill ((armReleases H).flatMap Release.ordinary) (OwnerStep.loss h)

theorem column_drops_split {q : ℕ} (H : Relaxed.Trace q) (h : ℕ→ℕ) :
    columnDrops h H.ownerColumns ≤ ordinaryFee H h + externalFee H h := by
  classical
  have covers : (steps H.ownerColumns).Subperm
      (((armReleases H).flatMap Release.ordinary)++Cohort.paidExternal H) := by
    apply H.steps_nodup.subperm
    intro a m
    by_cases yes : a∈(Cohort.paidRelease H a.old).ordinary
    · have v := (Cohort.owner_real_bound ((H.owner_step_iff a).mp m)).1
      exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨_,List.mem_map.mpr ⟨a.old,List.mem_range.mpr v,rfl⟩,yes⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m,by simpa using yes⟩)
  have off : bill (Cohort.paidExternal H) (OwnerStep.loss h)≤externalFee H h := by
    rw [externalFee,bill_map]
    apply bill_mono
    intro e _
    simp only [OwnerStep.loss,drop,capped]
    omega
  have charge := bill_subperm covers (OwnerStep.loss h)
  rw [(step_scores h H.ownerColumns).2,bill_append] at charge
  exact charge.trans (Nat.add_le_add_left off _)

theorem close_negative {A B D : ℕ}
    (ordinary : ∀q,∀H : Relaxed.Trace q, ordinaryFee H (rank H.activity) ≤
      bill (armReleases H) (Release.roundFee (rank H.activity))+
      ∑o∈H.shortPool,drop (capped (rank H.activity) o.left.donor) (o.left.target,o.right.target))
    (rounds : ∀q,∀H : Relaxed.Trace q,12*bill (armReleases H) (Release.roundFee (rank H.activity))
      ≤ H.cost+A*(H.n+actualMeter H))
    (exits : ∀q,∀H : Relaxed.Trace q,12*externalFee H (rank H.activity)
      ≤ H.cost+B*(H.n+actualMeter H))
    (signed : ∀q,∀H : Relaxed.Trace q,12*(∑o∈H.shortPool,drop (capped (rank H.activity) o.left.donor)
      (o.left.target,o.right.target)) ≤ H.cost+D*(H.n+actualMeter H)) :
    ∀q,∀H : Relaxed.Trace q,4*columnDrops (rank H.activity) H.ownerColumns
      ≤H.cost+(A+B+D)*(H.n+actualMeter H) := by
  intro q H
  have base := column_drops_split H (rank H.activity)
  have one := ordinary q H
  have two := rounds q H
  have three := exits q H
  have four := signed q H
  nlinarith only [base,one,two,three,four,Nat.zero_le (A*(H.n+actualMeter H)),
    Nat.zero_le (B*(H.n+actualMeter H)),Nat.zero_le (D*(H.n+actualMeter H))]

#print axioms column_drops_split
#print axioms close_negative
end
end SplayLaminar.ArmWord
