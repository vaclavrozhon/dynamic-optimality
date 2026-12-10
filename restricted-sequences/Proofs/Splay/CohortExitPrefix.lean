import Splay.CohortExitOwner

/-! A uniform donor prefix bound applies to any set of targets billed to
their first nonordinary departure before the selected cutoff. -/
namespace DequeSplay.Cohort
open CohortBudget
namespace Follow
variable {H : Trace} {s : Nat} {seed : List Nat}

theorem loss_date_unique (F : Follow H s seed) {u v y} (su : s≤u) (sv : s≤v)
    (vu : u<H.n) (vv : v<H.n) (a : y∈F.members u) (b : y∈F.members v)
    (ua : y∉F.members (u+1)) (vb : y∉F.members (v+1)) : u=v := by
  rcases lt_trichotomy u v with lt|eq|gt
  · exact (ua ((F.shrinks (by omega) (by omega : u+1≤v) (by omega)).subset b)).elim
  · exact eq
  · exact (vb ((F.shrinks (by omega) (by omega : v+1≤u) (by omega)).subset a)).elim

theorem bad_prefix_card (F : Follow H s seed) (horizon : Nat) (E : Finset Nat)
    (exits : ∀y∈E,∃t,t<horizon ∧ F.BadExit t y) :
    E.card ≤ 3*(1+(F.dates.filter (·<horizon)).length) := by
  classical
  let ds := F.dates.filter (·<horizon)
  let D := ds.toFinset
  let day (y : Nat) := if m : y∈E then (exits y m).choose else 0
  have daySpec {y} (m : y∈E) : day y<horizon ∧ F.BadExit (day y) y := by
    simpa only [day,dite_eq_left m] using (exits y m).choose_spec
  have exactD : ∀t,t<horizon→(t∈D ↔ F.Multi t) := by
    intro t lo
    simp only [D,ds,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,lo,and_true]
    simpa using multi_dates F t
  have size : D.card=ds.length := List.toFinset_card_of_nodup ((dates_nodup F).filter _)
  have bill := Finset.card_le_card_of_injOn (s:=E) (t:=Finset.range (3*(1+D.card)))
    (fun y => F.ticket D (day y) y) (fun y _=>Finset.mem_range.mpr (F.ticket_lt _ _ _)) (by
      intro x hx y hy eq
      exact F.ticket_injective D horizon exactD (daySpec hx).1 (daySpec hy).1 (daySpec hx).2 (daySpec hy).2 eq)
  simpa only [Finset.card_range,size,ds] using bill

end Follow

theorem transition_by_old_target {H : Trace} {a b : OwnerStep}
    (ha : H.OwnerTransition a) (hb : H.OwnerTransition b) (old : a.old=b.old)
    (target : a.target=b.target) : a=b := by
  have matchNext : a.next=b.next := by
    rcases lt_trichotomy a.next b.next with lt|eq|gt
    · have m := hb.no_middle a.next (old ▸ ha.increasing) lt
      exact (m (target ▸ ha.next)).elim
    · exact eq
    · have m := ha.no_middle b.next (old.symm ▸ hb.increasing) gt
      exact (m (target.symm ▸ hb.next)).elim
  cases a; cases b
  simp_all

/-- Expose a donor's actual physical date through genuine postdeath tracking. -/
theorem exit_or_ordinary {H : Trace} {q : OwnerStep} (owned : H.OwnerTransition q)
    (valid : q.old<H.n) (pop : H.op q.old=.pop q.old)
    (no : q∉(release H q.old).ordinary) :
    ∃t,t<H.n ∧ (track H q.old valid pop).BadExit t q.target := by
  obtain ⟨t,_,h,_,_,bad|⟨date,ordinary⟩⟩ := owner_exit_real owned valid pop
  · exact ⟨t,h,bad⟩
  · exact (no (ordinary_in_release valid pop date ordinary)).elim
end DequeSplay.Cohort
