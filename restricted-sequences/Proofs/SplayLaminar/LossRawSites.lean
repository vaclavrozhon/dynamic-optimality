import SplayLaminar.LossVolume
import SplayLaminar.LossReceiptCone
import SplayLaminar.LossSnapshotColors

/-! A distinct receipt for each genuine loss in the fresh-recontact census,
with its unique previous actual date. -/
namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H : Execution)

def rawLosses : Finset (Σ _ : Fin H.dates, Nat) := univ.sigma H.lossReceipts
abbrev RawLoss := ↥H.rawLosses

theorem rawLosses_card : H.rawLosses.card = ∑j:Fin H.dates, (H.lossReceipts j).card := by
  simp [rawLosses]

namespace RawLoss
variable {H}
def receipt (s : H.RawLoss) : Fin H.dates := s.val.1
def name (s : H.RawLoss) : Nat := s.val.2
theorem mem_loss (s : H.RawLoss) : s.name ∈ H.lossReceipts s.receipt := (mem_sigma.mp s.property).2
def donor (s : H.RawLoss) : Fin H.dates := Classical.choose (mem_filter.mp s.mem_loss).2

theorem next (s : H.RawLoss) : H.Recontact s.donor s.receipt s.name :=
  (Classical.choose_spec (mem_filter.mp s.mem_loss).2).1

theorem lost (s : H.RawLoss) : H.Lost s.donor s.name :=
  (Classical.choose_spec (mem_filter.mp s.mem_loss).2).2

theorem name_fresh (s : H.RawLoss) : ¬H.old s.receipt.val s.name :=
  (H.fresh_iff s.receipt.isLt s.next.second).2
    ((H.mem_fresh s.receipt.isLt).1 (mem_filter.mp s.mem_loss).1).2

theorem name_at_donor (s : H.RawLoss) : s.name ∈ H.freshNames s.donor.val := by
  apply H.mem_fresh s.donor.isLt |>.2
  exact ⟨s.next.first,(H.fresh_iff s.donor.isLt s.next.first).1
    (fun ⟨k,h,e⟩=>s.name_fresh ⟨k,h.trans s.next.lt,e⟩)⟩

@[ext] theorem ext {s t : H.RawLoss} (date : s.receipt=t.receipt) (name : s.name=t.name) : s=t := by
  apply Subtype.ext
  cases s with
  | mk sv sp =>
    cases t with
    | mk tv tp =>
      cases sv with
      | mk a x =>
        cases tv with
        | mk b y =>
          change a=b at date
          change x=y at name
          subst b;subst y;rfl

theorem snapshot_injective {s t : H.RawLoss} {cut:Nat} (name:s.name=t.name)
    (a:s.donor.val<cut) (b:cut ≤ s.receipt.val)
    (c:t.donor.val<cut) (d:cut ≤ t.receipt.val) : s=t :=
  ext ((s.next.same_gap (name ▸ t.next) a b c d).2) name

theorem donor_name_injective {s t : H.RawLoss} (d:s.donor=t.donor) (name:s.name=t.name) : s=t := by
  apply snapshot_injective name (Nat.lt_succ_self s.donor.val) s.next.lt
    (by rw [← d];exact Nat.lt_succ_self _) (by rw [d];exact t.next.lt)

theorem side_injective {s t : H.RawLoss} {h : Nat} (d:s.donor=t.donor)
    (hside : (H.word s.receipt ≤ h ∧ H.word t.receipt ≤ h ∧ h ≤ s.name ∧ h ≤ t.name) ∨
             (s.name ≤ h ∧ t.name ≤ h ∧ h ≤ H.word s.receipt ∧ h ≤ H.word t.receipt)) : s=t := by
  have nextT : H.Recontact s.donor t.receipt t.name := d ▸ t.next
  have lostT : H.Lost s.donor t.name := d ▸ t.lost
  exact donor_name_injective d (s.next.same_outer_side nextT s.lost lostT hside)

end RawLoss
end
end SplayLaminar.Preorder.Execution
#print axioms SplayLaminar.Preorder.Execution.RawLoss.snapshot_injective
