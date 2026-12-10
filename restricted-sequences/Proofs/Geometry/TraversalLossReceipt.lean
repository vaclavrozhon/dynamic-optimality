import Geometry.TraversalLossSchedule
import Geometry.TraversalLossCone
import SplayLaminar.GeometricDaughterTime

/-! Retained singleton cells and hanging input-subtree cells touched by
actual Greedy rows. These definitions retain the chronological date and
the original key of every contact and transfer. -/
namespace DequeTraversal.Trace
open BinaryTree SplayTree SplayLaminar.Preorder
open SplayLaminar.Preorder.Retained SplayLaminar.Preorder.Retained.Geometric Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} (A : Trace n) (H : Execution)

def cellAt (t y : Nat) : Sum Nat Nat :=
  let p := Geometric.owner H.input (A.src t)
  if y ∈ p.top then .inl y else .inr (branch H p.name y)

def cells := A.contactSites.image fun x => (x.1,A.cellAt H x.1 x.2)

namespace Receipt
variable {A H}
def oldDate (G : StaticSchedule A H) (s : A.Receipt) : Fin H.dates :=
  ⟨s.donor, G.dates ▸ A.hit_time s.gap.1⟩
def newDate (G : StaticSchedule A H) (s : A.Receipt) : Fin H.dates :=
  ⟨s.val.1, G.dates ▸ A.hit_time s.gap.2.1⟩
def giver (G : StaticSchedule A H) (s : A.Receipt) := (layout H).owner (s.oldDate G)
def getter (G : StaticSchedule A H) (s : A.Receipt) := (layout H).owner (s.newDate G)
def nearPort (G : StaticSchedule A H) (s : A.Receipt) := branch H (s.giver G) s.val.2
def farPort (G : StaticSchedule A H) (s : A.Receipt) := branch H (s.getter G) s.val.2

theorem crosses (G : StaticSchedule A H) (s : A.Receipt) (diff : s.giver G ≠ s.getter G) :
    s.val.2 ∉ (Geometric.owner H.input (s.giver G)).top ∧
    s.donor < (layout H).cut (s.nearPort G) ∧
    (layout H).cut (s.nearPort G) ≤ s.val.1 ∧
    s.donor < (layout H).cut (s.getter G) ∧ (layout H).cut (s.getter G) ≤ s.val.1 :=
  branch_cross_of_rows H (i:=s.oldDate G) (j:=s.newDate G) s.gap.2.2.1
    (G.subtree s.gap.1) (G.subtree s.gap.2.1) diff

theorem old_cell (G : StaticSchedule A H) (s : A.Receipt) :
    (s.donor,A.cellAt H s.donor s.val.2) ∈ A.cells H :=
  mem_image.mpr ⟨⟨s.donor,s.val.2⟩,A.mem_contactSites.mpr s.gap.1,rfl⟩

theorem key_old (G : StaticSchedule A H) (s : A.Receipt) :
    (Geometric.owner H.input (A.src s.donor)).name = s.giver G :=
  congrArg (fun k => (Geometric.owner H.input k).name) (G.source (s.oldDate G))

theorem old_frame (G : StaticSchedule A H) (s : A.Receipt) :
    Geometric.owner H.input (s.giver G) = Geometric.owner H.input (A.src s.donor) := by
  rw [← s.key_old G]
  apply owner_eq H.inputBST
  have m := (Geometric.owner_spec H.inputBST (x:=H.word (s.oldDate G))
    (request_in (H.row_mem (s.oldDate G).isLt))).1
  rw [← G.source (s.oldDate G)] at m
  exact ⟨m,name_in_top m⟩

theorem external_cell (G : StaticSchedule A H) (s : A.Receipt) (diff : s.giver G ≠ s.getter G) :
    A.cellAt H s.donor s.val.2 = .inr (s.nearPort G) := by
  have off := (s.crosses G diff).1
  rw [s.old_frame G] at off
  simp [cellAt,off,nearPort,s.key_old G]

theorem same_donor_name {s v : A.Receipt} (d : s.donor = v.donor) (h : s.val.2 = v.val.2) :
    s=v :=
  same_cut h (Nat.lt_succ_self _) s.gap.2.2.1 (by omega : v.donor < s.donor+1)
    (by rw [d]; exact v.gap.2.2.1)

/-- Two left-facing receipts from the same donor that share a child
interval have the very same target. All target ranks are strictly above
both required receiving pivots in this orientation. -/
theorem common_side {s v : A.Receipt} (d : s.donor = v.donor)
    (order : (A.src s.val.1 < v.val.2 ∧ A.src v.val.1 < s.val.2) ∨
      (v.val.2 < A.src s.val.1 ∧ s.val.2 < A.src v.val.1)) : s=v := by
  apply same_donor_name d
  by_contra neq
  have sy := s.gap.1
  have vy := v.gap.1
  rcases lt_or_gt_of_ne neq with lt | gt <;> rcases order with o | o
  · exact (A.receipt_cone v.gap d.ge (d ▸ v.gap.2.2.1) (by omega) (by omega)) sy
  · exact (A.receipt_cone s.gap d.le (d.symm ▸ s.gap.2.2.1) (by omega) (by omega)) vy
  · exact (A.receipt_cone s.gap d.le (d.symm ▸ s.gap.2.2.1) (by omega) (by omega)) vy
  · exact (A.receipt_cone v.gap d.ge (d ▸ v.gap.2.2.1) (by omega) (by omega)) sy
end Receipt
end
end DequeTraversal.Trace
