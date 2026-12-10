import Splay.CohortExitTickets
import Splay.CohortBudgetColumns
import Splay.CohortResidency

/-! Identify the actual owner at the first internal loss, even when between
the two durable owners there are transient pairings or individual promotions. -/
namespace DequeSplay.Cohort
open Forest CohortBudget

theorem receipt_death {H : Trace} (e : H.Receipt) : H.op e.donor=.pop e.donor := by
  have row := e.pair
  have eb := e.before
  have ev := e.valid
  have live := ((H.capture_path row).interior (H.ordered _ (by omega))).1
  exact (H.exact_death (by omega) (root_mem live)).2

theorem receipt_seed {H : Trace} (e : H.Receipt) : e.target∈names H e.donor e.donor :=
  List.mem_map.mpr ⟨(e.acquire,e.target),receipt_mem e,rfl⟩

/-- Every target in an adjacent-owner column has a unique first departure.
At an internal exit the actual new durable owner is *exactly* the specified
next owner; transient captures can never skip it. -/
theorem owner_exit {H : Trace} {q : OwnerStep} (owned : H.OwnerTransition q)
    {seed : List Nat} (F : Follow H (q.old+1) seed) (old : q.target∈seed) :
    ∃t,q.old+1≤t ∧ t<H.n ∧ q.target∈F.members t ∧ q.target∉F.members (t+1) ∧
      (F.BadExit t q.target ∨ (t∈F.dates ∧ (q.next,q.target)∈(F.activeRound t).ordinary)) := by
  classical
  obtain ⟨a,ao,ay⟩ := owned.old
  obtain ⟨b,bo,byT⟩ := owned.next
  have pv := a.valid
  have succ := owned.increasing
  have after := a.next_acquisition b (ay.trans byT.symm) (by omega)
  obtain ⟨t,lo,tH,hit,depart⟩ := F.seed_exits (by omega) old
  refine ⟨t,lo,tH,hit,depart,?_⟩
  by_cases i : Internal H t (F.members t) q.target
  · obtain ⟨x,adjacent,e,ex,ey,et⟩ := i
    have eb := e.before
    have bafter : t≤b.acquire := by
      by_contra! bad
      have no := ((F.resident (u:=q.old+1) (v:=t) (by omega) lo (by omega) hit)
        b.acquire (by omega) bad).2 b.donor
      exact no (by simpa [byT] using b.pair)
    have same : x=q.next := by
      rcases lt_trichotomy x q.next with lt|eq|gt
      · exact (owned.no_middle x (by omega) lt ⟨e,ex,ey⟩).elim
      · exact eq
      · have := b.next_acquisition e (byT.trans ey.symm) (by omega)
        have := b.before
        omega
    rw [same] at ex adjacent
    have nm : 2≤(F.members t).length := by
      cases xs : F.members t with
      | nil => simp [xs,adj] at adjacent
      | cons a as =>
        cases as with
        | nil => simp [xs,adj] at adjacent
        | cons z zs => simp
    have cap := e.pair
    rw [et,ex,ey] at cap
    have active : Active H t (F.members t) :=
      ⟨(H.capture_installs tH cap).1,q.target,hit,
        ((H.capture_path cap).interior (H.ordered t (by omega))).2.1⟩
    exact .inr ⟨F.mem_dates.mpr ⟨tH,lo,nm,active⟩,F.ordinary_mem.mpr ⟨adjacent,e,ex,ey,et⟩⟩
  · exact .inl ⟨lo,tH,hit,depart,i⟩

theorem owner_exit_real {H : Trace} {q : OwnerStep} (owned : H.OwnerTransition q)
    (val : q.old<H.n) (pop : H.op q.old=.pop q.old) :
    let F := track H q.old val pop
    ∃t,q.old+1≤t ∧ t<H.n ∧ q.target∈F.members t ∧ q.target∉F.members (t+1) ∧
      (F.BadExit t q.target ∨ (t∈F.dates ∧ (q.next,q.target)∈(F.activeRound t).ordinary)) := by
  obtain ⟨a,eq,name⟩ := owned.old
  apply owner_exit owned
  simpa [←eq,←name] using receipt_seed a

theorem owner_real_bound {H : Trace} {q : OwnerStep} (owned : H.OwnerTransition q) :
    q.old<H.n ∧ H.op q.old=.pop q.old := by
  obtain ⟨a,eq,ay⟩ := owned.old
  simpa [←eq] using And.intro a.valid (receipt_death a)

theorem multi_dates {H s seed} (F : Follow H s seed) (u) :
    u∈F.dates.toFinset ↔ F.Multi u := by
  simp only [List.mem_toFinset,F.mem_dates,Follow.Multi]
  tauto

theorem dates_nodup {H s seed} (F : Follow H s seed) : F.dates.Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem ordinary_in_release {H : Trace} {q : OwnerStep} (v : q.old<H.n)
    (pop : H.op q.old=.pop q.old) {t}
    (d : t∈(track H q.old v pop).dates) (m : (q.next,q.target)∈((track H q.old v pop).activeRound t).ordinary) :
    q∈(release H q.old).ordinary := by
  have yes : q.old<H.n ∧ H.op q.old=.pop q.old := ⟨v,pop⟩
  simp only [release,dite_eq_left yes,releaseOf,Release.ordinary]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨t,d,rfl⟩,
    List.mem_map.mpr ⟨(q.next,q.target),m,by cases q; rfl⟩⟩

end DequeSplay.Cohort
