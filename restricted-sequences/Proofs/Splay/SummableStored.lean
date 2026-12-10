import Splay.ShortObservation
import Splay.BufferedCalendar
import Mathlib.Tactic

/-! Every paid exposed root of a held left key after the tag cut is
charged to a genuinely visible multi-member date of its own cohort. -/
namespace DequeSplay.Relaxed.Trace.ShortObservation
open Finset Forest Cohort Classical
variable {κ : Nat} {H : Trace κ} (o : H.ShortObservation)
noncomputable section

theorem stored_visits_le (J : TimeSlabs) (held : o.left.acquire≤J.upper (J.index o.right.date)) :
    (o.buffered.visits J).card≤o.age := by
  apply card_le_card
  intro t tm
  obtain ⟨range,early,exposed,paid⟩:=mem_filter.1 tm
  have prior : t<o.row:=mem_range.1 range
  have seenL : o.left.target∈(H.atTime t).roots:=exposed
  have cut : o.left.acquire<t:=held.trans_lt early
  have released : o.left.donor<t:=Nat.lt_of_not_ge (fun h=>o.left.hidden_while_held cut h seenL)
  let p:=o.left.donor
  let F:=track H p o.left.valid (receipt_donor_pop o.left)
  have tv:t<H.n:=prior.trans o.valid
  have base:p+1≤t:=released
  have kept (e : H.Receipt) (owner : e.donor=p) (ires : e.residentAt o.row)
      (rooted : e.target∈(H.atTime o.row).roots) : e.target∈F.members t := by
    have initial : e.target∈names H p p := by
      apply List.mem_map.2
      exact ⟨(e.acquire,e.target),owner ▸ receipt_mem e,rfl⟩
    have start : e.target∈F.members (p+1):=by rw [F.initial];exact initial
    have alive:=H.live_before_death ires.2.1 (root_mem rooted)
    apply F.kept_of_clean (u:=p+1) (by omega) base tv.le (prior.le.trans alive) start
    intro d lo hi
    apply ires.2.2 d (by omega) (by omega)
  have c:=kept o.left rfl o.leftLive o.roots.1
  have z:=kept o.right o.sameDonor.symm o.rightLive o.roots.2
  have zRoot : o.right.target∈(H.atTime t).roots := by
    cases F.placed t base tv.le with
    | active pre post path => rw [path];simp [z]
    | parked a K pre post order eq =>
      apply False.elim
      apply root_not_below (H.ordered _ tv.le) order _ seenL
      apply root_mem
      rw [eq]
      simp [c]
  apply mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 tv,paid,o.left,o.right,rfl,o.sameDonor.symm,
    o.left.resident_before o.leftLive released prior.le,
    o.right.resident_before o.rightLive (o.sameDonor ▸ released) prior.le,o.ordered,seenL,zRoot⟩,prior⟩

#print axioms stored_visits_le
end
end DequeSplay.Relaxed.Trace.ShortObservation
