import SplaySplit.PerturbedRawGeometry

/-! The raw rank-calendar census on actual split receipts. Its bracket
charges a pair (date,site) to a true visit, once across all source groups.
The one-return-per-side condition comes from the native donor cone. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
namespace RawCalendar
variable {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)

def datedVisits : Finset (Nat × Nat) :=
  (visitPoints plan.rows.get).image (fun point => (point.1.val, point.2))

theorem datedVisits_volume : (datedVisits plan).card ≤ plan.visitVolume :=
  card_image_le.trans_eq plan.visitPoints_volume

def rawWins : Finset (Nat × LossSite plan.rows.get) :=
  ((range plan.rows.length) ×ˢ extSites plan bst).filter (fun pair =>
    ∃ g : Fin plan.rows.length, g.val = pair.1 ∧
      (plan.calendar bst).owner g = roster plan bst pair.2 ∧
        pair.2.target ∈ (plan.rows.get g).hits)

theorem wins_price : (rawWins plan bst).card ≤ plan.visitVolume := by
  apply le_trans (b := (datedVisits plan).card) _ (datedVisits_volume plan)
  apply card_le_card_of_injOn (fun pair : Nat × LossSite plan.rows.get => (pair.1, pair.2.target))
  · intro pair member
    obtain ⟨_, g, date, _, hit⟩ := mem_filter.1 member
    exact mem_image.2 ⟨⟨g, pair.2.target⟩, visitPoints_mem.2 hit, Prod.ext date rfl⟩
  · intro first fm second sm same
    obtain ⟨firstMem, g, gdate, gown, _⟩ := mem_filter.1 fm
    obtain ⟨secondMem, h, hdate, hown, _⟩ := mem_filter.1 sm
    have date := congrArg Prod.fst same
    have target := congrArg Prod.snd same
    change first.1 = second.1 at date
    change first.2.target = second.2.target at target
    have gh : g = h := Fin.ext (gdate.trans (date.trans hdate.symm))
    have own := gown.symm.trans ((congrArg (plan.calendar bst).owner gh).trans hown)
    have daughter : outgoing plan bst first.2 = outgoing plan bst second.2 := by
      unfold outgoing
      rw [own, target]
    have left := crossing_entry plan bst (external_of_mem plan bst (mem_product.1 firstMem).2)
    have right := crossing_entry plan bst (external_of_mem plan bst (mem_product.1 secondMem).2)
    rw [←daughter] at right
    exact Prod.ext date (LossSite.eq_at_cut target left.1 left.2 right.1 right.2)

theorem receipt_daughter (s : LossSite plan.rows.get)
    (off : s.target ∉ (owner plan.queryTree (destination plan bst s)).top) :
    IsDaughter plan bst s.receiver (receiving plan bst s) s.target := by
  have data := (branch_spec_of_member (plan.skeleton bst) (plan.skeletonDate bst s.receiver)
    (receiver_member plan bst s)).resolve_left off
  rw [plan.static_word bst s.receiver] at data
  exact data

include bst in
theorem same_donor_side {s t : LossSite plan.rows.get} {boundary : Nat}
    (donor : s.donor = t.donor)
    (side : ((plan.rows.get s.receiver).source ≤ boundary ∧
        (plan.rows.get t.receiver).source ≤ boundary ∧ boundary ≤ s.target ∧ boundary ≤ t.target) ∨
      (s.target ≤ boundary ∧ t.target ≤ boundary ∧ boundary ≤ (plan.rows.get s.receiver).source ∧
        boundary ≤ (plan.rows.get t.receiver).source)) : s = t := by
  have other : ContactLog.Contact plan.rows.get s.donor t.receiver t.target := by
    simpa only [donor] using t.contact
  have lost : t.target ∈ (plan.rows.get s.donor).packing.losses := by simpa only [donor] using t.lost
  exact LossSite.eq_of_donor_target donor
    (plan.global_same_outer_side bst s.contact other s.lost lost side)

theorem return_unique {s t : LossSite plan.rows.get}
    (sOff : s.target ∉ (owner plan.queryTree (destination plan bst s)).top)
    (tOff : t.target ∉ (owner plan.queryTree (destination plan bst t)).top)
    (donor : s.donor = t.donor) (same : receiving plan bst s = receiving plan bst t)
    (side : leftReturn plan s = leftReturn plan t) : s = t := by
  have first := receipt_daughter plan bst s sOff
  have second := receipt_daughter plan bst t tOff
  have sn : s.target ∈ (plan.calendar bst).inside (receiving plan bst t) := same ▸ first.2.2.1
  have tn : t.target ∈ (plan.calendar bst).inside (receiving plan bst s) := same ▸ second.2.2.1
  rcases first.2.2.2.2 with i | i <;> rcases second.2.2.2.2 with j | j
  · exact same_donor_side plan bst (boundary := min s.target t.target) donor (.inl
      ⟨by have := i _ first.2.2.1; have := i _ tn; omega,
        by have := j _ sn; have := j _ second.2.2.1; omega, min_le_left .., min_le_right ..⟩)
  · have left : leftReturn plan s = true := decide_eq_true (i _ first.2.2.1)
    have right : leftReturn plan t = false := decide_eq_false (not_lt_of_gt (j _ second.2.2.1))
    simp [left, right] at side
  · have left : leftReturn plan s = false := decide_eq_false (not_lt_of_gt (i _ first.2.2.1))
    have right : leftReturn plan t = true := decide_eq_true (j _ second.2.2.1)
    simp [left, right] at side
  · exact same_donor_side plan bst (boundary := max s.target t.target) donor (.inr
      ⟨le_max_left .., le_max_right ..,
        by have := i _ first.2.2.1; have := i _ tn; omega,
        by have := j _ sn; have := j _ second.2.2.1; omega⟩)

theorem external_estimate (q : Nat) (positive : 0 < q) :
    q * (extSites plan bst).card ≤
      2 * q * ((extSites plan bst).image (fun s => (rawGroup plan bst s, s.donor.val))).card +
      2 * (q*q) * ((extSites plan bst).image (fun s => (rawGroup plan bst s, receiving plan bst s))).card +
      plan.visitVolume := by
  apply le_trans _ (Nat.add_le_add_left (wins_price plan bst) _)
  apply SplayLossRuns.group_sites (extSites plan bst) (rawWins plan bst) (rawGroup plan bst)
    (fun s => s.donor.val) LossSite.target (receiving plan bst) _ (external_order plan bst) _ _ q positive
  · exact fun s sm t tm group target =>
      congrArg (receiving plan bst) (equal_target plan bst sm tm group target)
  · intro s sm t tm group row column
    exact return_unique plan bst (external_of_mem plan bst sm).2 (external_of_mem plan bst tm).2
      (Fin.ext row) column (congrArg (fun g : Nat × Nat × Bool => g.2.2) group)
  · intro i im j jm k km v vm gI gK gV rI rK _ earlier lower upper
    have extI := external_of_mem plan bst im
    have extV := external_of_mem plan bst vm
    have dI := issuing_daughter plan bst extI
    have dK := issuing_daughter plan bst (external_of_mem plan bst km)
    have oi := congrArg (fun g : Nat × Nat × Bool => g.2.1) gI
    have ok := congrArg (fun g : Nat × Nat × Bool => g.2.1) gK
    have ov := congrArg (fun g : Nat × Nat × Bool => g.2.1) gV
    change outgoing plan bst i = outgoing plan bst j at oi
    change outgoing plan bst k = outgoing plan bst j at ok
    change outgoing plan bst v = outgoing plan bst j at ov
    have root : outgoing plan bst j ∈ (plan.calendar bst).roots := oi ▸ dI.1
    let entry : Fin plan.rows.length :=
      ⟨(plan.calendar bst).cut (outgoing plan bst j), plan.calendar_entry bst root⟩
    have before : v.donor < entry := by
      change v.donor.val < (plan.calendar bst).cut (outgoing plan bst j)
      rw [←ov]
      exact (crossing_entry plan bst extV).1
    have sameI : i.donor = j.donor := Fin.ext rI
    have sameK : k.donor = j.donor := Fin.ext rK
    have left : i.target ∈ (plan.rows.get j.donor).hits := by simpa only [sameI] using i.contact.first
    have right : k.target ∈ (plan.rows.get j.donor).hits := by simpa only [sameK] using k.contact.first
    have inLeft : i.target ∈ (plan.calendar bst).inside (outgoing plan bst j) := oi ▸ dI.2.2.1
    have inRight : k.target ∈ (plan.calendar bst).inside (outgoing plan bst j) := ok ▸ dK.2.2.1
    have win := plan.same_row_bracket bst lower upper left right earlier before v.contact.first
      (plan.calendar_ambient bst root inLeft) (plan.calendar_ambient bst root inRight)
    apply mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 j.donor.isLt, vm⟩, ?_⟩
    exact ⟨j.donor, rfl, (congrArg (fun g : Nat × Nat × Bool => g.1) gV).symm, win.1⟩

end RawCalendar
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.RawCalendar.wins_price
#print axioms SplaySplit.Perturbed.RawCalendar.return_unique
#print axioms SplaySplit.Perturbed.RawCalendar.external_estimate
