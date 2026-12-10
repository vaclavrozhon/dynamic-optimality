import Splay.RelaxedReceipts
import Splay.ReceiptSlabs

/-! One encounter is a consecutive pair of *actual* minimum-spine roots,
with the still-current individual date of its larger endpoint. Its recording
time can be any state in the smaller endpoint's lifetime. -/
namespace DequeSplay.Relaxed.Trace
open Forest
variable {κ : Nat}

structure Encounter (H : Trace κ) where
  donor : Nat
  target : Nat
  date : Nat
  seen : Nat
  path : (H.atTime seen).Consecutive donor target
  tag : H.Tag seen target date
  valid : seen≤H.n

namespace Encounter
variable {H : Trace κ}

theorem visible (a : H.Encounter) : a.target∈(H.atTime a.seen).roots :=
  (a.path.interior (H.ordered _ a.valid)).2.1

theorem owner_visible (a : H.Encounter) : a.donor∈(H.atTime a.seen).roots :=
  (a.path.interior (H.ordered _ a.valid)).1

theorem target_after (a : H.Encounter) : a.donor<a.target :=
  (a.path.interior (H.ordered _ a.valid)).2.2.1

theorem alive (a : H.Encounter) : a.seen≤a.donor :=
  H.live_before_death a.valid (root_mem a.owner_visible)

theorem before (a : H.Encounter) : a.date<a.donor := a.tag.1.trans_le a.alive

theorem far (a : H.Encounter) : (H.op a.date).Far a.target := by
  obtain ⟨_,old⟩:=H.tag_exists a.valid (root_mem a.owner_visible)
  exact (H.increasing_tags a.valid a.target_after a.owner_visible a.visible old a.tag).2

theorem global_on_date (a : H.Encounter) : (H.atTime (a.date+1)).Global a.target :=
  (H.step _ (a.tag.1.trans_le a.valid)).root_after a.tag.2.1

/-- The later promotion precedes the earlier donor's death. Seeing the
earlier target prior to this promotion seals its interval; seeing it later
instead invokes blocking by the new root. -/
theorem flank_le (a b : H.Encounter) (rank : a.donor<b.donor) (dates : a.date<b.date)
    (old : b.date<a.donor) : a.target≤b.target := by
  by_cases overlap : b.date<a.seen
  · exact (H.below_later_tag a.valid a.tag dates overlap b.tag.2.1
      (by have := a.alive; have := b.target_after; omega) a.visible).le
  · apply Nat.le_of_not_gt
    intro crossed
    exact H.consecutive_seals a.path (by omega : a.seen≤b.date+1)
      (by have := b.tag.1; have := b.valid; omega) (by omega)
      (rank.trans b.target_after) crossed b.global_on_date.visible

/-- A later donor inside the first interval cannot have its own literal
encounter before the first donor dies. This works for arbitrary encounters. -/
theorem straddles (a b : H.Encounter) (rank : a.donor<b.donor) (dates : a.date<b.date)
    (inside : b.donor<a.target) : a.donor<b.seen := by
  apply Nat.lt_of_not_ge; intro early
  rcases Nat.le_total a.seen b.seen with first|first
  · exact H.consecutive_seals a.path first b.valid early rank inside b.owner_visible
  · have targets := H.below_later_tag a.valid a.tag dates (b.tag.1.trans_le first)
      b.tag.2.1 (by have := a.alive; have := b.target_after; omega) a.visible
    exact H.consecutive_seals b.path first a.valid (a.alive.trans rank.le)
      inside targets a.visible

/-- Two encounters on one donor whose distinct, ordered dates precede
both recording times have ordered targets and ordered encounters. -/
theorem order_after (a b : H.Encounter) (same : a.donor=b.donor)
    (dates : a.date<b.date) (old : b.date<a.seen) :
    a.target<b.target ∧ a.seen<b.seen := by
  have small := H.below_later_tag a.valid a.tag dates old b.tag.2.1
    (by have := a.alive; have := b.target_after; omega) a.visible
  refine ⟨small,Nat.lt_of_not_ge ?_⟩
  intro flip
  have other := H.consecutive_successor_mono (same ▸ b.path : (H.atTime b.seen).Consecutive a.donor b.target)
    a.path flip a.valid
  omega

def ofReceipt (e : H.Receipt) : H.Encounter where
  donor:=e.donor
  target:=e.target
  date:=e.date
  seen:=e.acquire
  path:=H.capture_path e.pair
  tag:=e.tagOnCapture
  valid:=e.before.le.trans e.valid.le

noncomputable def macroPredecessors (J : TimeSlabs) (a : H.Encounter) : Finset H.Receipt := by
  classical exact Finset.univ.filter (fun e : H.Receipt =>
    e.donor=a.donor ∧ J.upper (J.index a.date)<e.acquire ∧ e.acquire<a.seen)

noncomputable def macroLag (J : TimeSlabs) (a : H.Encounter) : ℕ :=
  (a.macroPredecessors J).card

end Encounter
end DequeSplay.Relaxed.Trace
