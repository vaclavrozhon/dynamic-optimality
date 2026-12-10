import SplayLaminar.MixedPartialReceipt
import SplayLaminar.MixedSparseProjection
import SplayLaminar.MixedRawStatic
import SplayLaminar.MixedGeometricTrees

/-! Genuine losing recontacts on the physical ranks of a partial preorder,
with a separate requested target for the input schedule geometry. -/
namespace SplayLaminar.Mixed.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder.Retained.Geometric (Piece owner all owner_spec owner_eq typed)
open SplayLaminar.Mixed.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
variable (E:PartialExecution)

def rawLosses : Finset (Σ _ : Fin E.dates,Nat) := univ.sigma E.lossReceipts
abbrev RawLoss := ↥E.rawLosses

theorem rawLosses_card : E.rawLosses.card=∑i:Fin E.dates,(E.lossReceipts i).card := by simp [rawLosses]

namespace RawLoss
variable {E}
def receipt (s:E.RawLoss) : Fin E.dates :=s.val.1
def name (s:E.RawLoss) : Nat :=s.val.2
theorem mem_loss (s:E.RawLoss) : s.name∈E.lossReceipts s.receipt := (mem_sigma.1 s.property).2
def donor (s:E.RawLoss) : Fin E.dates := Classical.choose (mem_filter.1 s.mem_loss).2
theorem next (s:E.RawLoss) : E.Recontact s.donor s.receipt s.name :=
  (Classical.choose_spec (mem_filter.1 s.mem_loss).2).1
theorem lost (s:E.RawLoss) : E.Lost s.donor s.name :=
  (Classical.choose_spec (mem_filter.1 s.mem_loss).2).2.1
theorem seen_at_receipt (s:E.RawLoss) : s.name∈E.names s.receipt :=(mem_filter.1 s.mem_loss).1
theorem active_at_receipt (s:E.RawLoss) : E.Active s.receipt s.name := (E.mem_names.1 s.seen_at_receipt).2
theorem active_at_donor (s:E.RawLoss) : E.Active s.donor s.name := (Classical.choose_spec (mem_filter.1 s.mem_loss).2).2.2
theorem seen_at_donor (s:E.RawLoss) : s.name∈E.names s.donor := E.mem_names.2 ⟨s.next.first,s.active_at_donor⟩
theorem in_support (s:E.RawLoss) : s.name∈E.footprint :=
  mem_biUnion.2 ⟨s.donor,mem_univ _,List.mem_toFinset.2 s.next.first⟩
theorem global (s:E.RawLoss) : E.Global s.name := E.global_of_active s.active_at_donor
theorem positive (s:E.RawLoss) : 0<E.dates := (Nat.zero_le s.donor.val).trans_lt s.donor.isLt
def projected (s:E.RawLoss) := E.project s.positive s.name
def roster (s:E.RawLoss) := (layout E.skeleton).owner s.donor
def destination (s:E.RawLoss) := (layout E.skeleton).owner s.receipt
theorem project_at_donor (s:E.RawLoss) : s.projected∈(E.skeleton.row s.donor.val).tree :=
  (E.project_cell s.positive s.donor _ s.global).1 s.active_at_donor
theorem project_at_receipt (s:E.RawLoss) : s.projected∈(E.skeleton.row s.receipt.val).tree :=
  (E.project_cell s.positive s.receipt _ s.global).1 s.active_at_receipt
@[ext] theorem ext {s t:E.RawLoss} (date:s.receipt=t.receipt) (name:s.name=t.name) : s=t := by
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
theorem snapshot_injective {s t:E.RawLoss} {cut:Nat} (name:s.name=t.name)
    (a:s.donor.val<cut) (b:cut ≤ s.receipt.val) (c:t.donor.val<cut) (d:cut ≤ t.receipt.val) : s=t :=
  ext ((s.next.same_gap (name ▸ t.next) a b c d).2) name
theorem donor_name_injective {s t:E.RawLoss} (dates:s.donor=t.donor) (name:s.name=t.name) : s=t := by
  exact snapshot_injective name (Nat.lt_succ_self s.donor.val) s.next.lt
    (by rw [←dates];exact Nat.lt_succ_self _) (by rw [dates];exact t.next.lt)
end RawLoss

def localSites := (univ:Finset E.RawLoss).filter (fun s=>s.roster=s.destination)
def retainedSites := (univ:Finset E.RawLoss).filter
  (fun s=>s.roster≠s.destination ∧ s.projected∈(SplayLaminar.Preorder.Retained.Geometric.owner E.input s.destination).top)
def extSites := (univ:Finset E.RawLoss).filter
  (fun s=>s.roster≠s.destination ∧ s.projected∉(SplayLaminar.Preorder.Retained.Geometric.owner E.input s.destination).top)

end
end SplayLaminar.Mixed.PartialExecution
