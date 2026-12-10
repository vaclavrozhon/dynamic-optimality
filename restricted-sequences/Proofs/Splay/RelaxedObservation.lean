import Splay.RelaxedEncounterVisibility
namespace DequeSplay.Relaxed.Trace
open Forest
variable {κ : Nat}

structure ResidentObservation (H : Trace κ) where
  left : H.Receipt
  right : H.Receipt
  sameDonor : left.donor=right.donor
  row : Nat
  leftLive : left.residentAt row
  rightLive : right.residentAt row
  pop : H.op row=.pop row
  adjacent : (H.atTime row).Consecutive left.target right.target

namespace ResidentObservation
variable {H : Trace κ}

theorem ordered (a : H.ResidentObservation) : a.left.target<a.right.target :=
  (a.adjacent.interior (H.ordered _ a.leftLive.2.1)).2.2.1

theorem captures_ordered (a : H.ResidentObservation) : a.left.acquire<a.right.acquire :=
  a.left.capture_order_same_donor a.right a.sameDonor a.ordered

theorem observed_tag (a : H.ResidentObservation) : H.Tag a.row a.right.target a.right.date :=
  a.right.resident_tag a.rightLive (root_mem (a.adjacent.interior
    (H.ordered _ a.leftLive.2.1)).2.1)

theorem row_lt_bound (a : H.ResidentObservation) : a.row<H.n := by
  have bound := a.leftLive.2.1
  have root := (a.adjacent.interior (H.ordered _ bound)).1
  have after := H.live_before_death bound (root_mem root)
  have death := (H.exact_death bound (root_mem root)).1
  omega

/-- An unpaired left resident is the deleted source or loses to its predecessor. -/
theorem extent {a b : H.ResidentObservation} (left : a.left=b.left)
    (right : a.right=b.right) (row : a.row=b.row) : a=b := by
  cases a; cases b; simp_all

theorem root_and_row_unique (a b : H.ResidentObservation)
    (name : a.left.target=b.left.target) (eq : a.row=b.row) : a=b := by
  have resident : b.left.residentAt a.row := eq ▸ b.leftLive
  have donor := a.left.resident_donor_unique b.left name a.leftLive resident
  have between : (H.atTime a.row).Consecutive a.left.target b.right.target := by
    rw [eq,name]; exact b.adjacent
  have m := H.consecutive_successor_mono a.adjacent between (Nat.le_refl _) a.leftLive.2.1
  have n := H.consecutive_successor_mono between a.adjacent (Nat.le_refl _) a.leftLive.2.1
  exact extent (a.left.same_pair b.left donor name)
    (a.right.same_pair b.right (a.sameDonor.symm.trans (donor.trans b.sameDonor)) (Nat.le_antisymm m n)) eq

theorem right_and_row_unique (a b : H.ResidentObservation)
    (same : a.right=b.right) (row : a.row=b.row) : a=b := by
  have both : (H.atTime a.row).Consecutive b.left.target a.right.target := by rw [row,same]; exact b.adjacent
  have aRoots:=a.adjacent.interior (H.ordered _ a.leftLive.2.1)
  have bRoots:=both.interior (H.ordered _ a.leftLive.2.1)
  apply a.root_and_row_unique b _ row
  rcases Nat.lt_trichotomy a.left.target b.left.target with xy|eq|yx
  · exact (H.consecutive_seals a.adjacent le_rfl a.leftLive.2.1
      (H.live_before_death a.leftLive.2.1 (root_mem aRoots.1)) xy bRoots.2.2.1 bRoots.1).elim
  · exact eq
  · exact (H.consecutive_seals both le_rfl a.leftLive.2.1
      (H.live_before_death a.leftLive.2.1 (root_mem bRoots.1)) yx aRoots.2.2.1 aRoots.1).elim

end ResidentObservation

noncomputable instance observationFinite (H : Trace κ) : Fintype H.ResidentObservation := by
  let code (o : H.ResidentObservation) : (H.Receipt × H.Receipt) × Fin H.n :=
    ((o.left,o.right),⟨o.row,o.row_lt_bound⟩)
  apply Fintype.ofInjective code
  intro a b e
  have both:=Prod.ext_iff.mp e
  obtain ⟨left,right⟩:=Prod.ext_iff.mp both.1
  exact ResidentObservation.extent left right (congrArg Fin.val both.2)

noncomputable abbrev observationPool (H : Trace κ) : Finset H.ResidentObservation := Finset.univ

namespace Encounter
variable {H : Trace κ}
def ofObservation (o : H.ResidentObservation) : H.Encounter where
  donor:=o.left.target
  target:=o.right.target
  date:=o.right.date
  seen:=o.row
  path:=o.adjacent
  tag:=o.observed_tag
  valid:=o.row_lt_bound.le

end Encounter
end DequeSplay.Relaxed.Trace
