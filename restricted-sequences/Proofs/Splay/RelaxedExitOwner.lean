import Splay.RelaxedExitLocal
import Splay.RelaxedColumns

/-! Identify each chronological owner transition with the actual first
physical exit from the older owner's tracked block. A loss of any resident
makes an active round with two or more residents productive. -/
namespace DequeSplay.Relaxed.Cohort
open Forest CohortBudget
variable {κ : Nat}

namespace Follow
variable {H : Trace κ} {s : Nat} {seed : List Nat}

def BadExit (F : Follow H s seed) (t y : Nat) : Prop :=
  s≤t ∧ t<H.n ∧ y∈F.members t ∧ y∉F.members (t+1) ∧ ¬Internal H t (F.members t) y

theorem shorter_of_loss (F : Follow H s seed) {t y : Nat} (start : s≤t) (valid : t<H.n)
    (now : y∈F.members t) (gone : y∉F.members (t+1)) :
    (F.members (t+1)).length < (F.members t).length := by
  by_contra! same
  exact gone ((F.next t start valid).subset.eq_of_length_le same ▸ now)

theorem seed_exits (F : Follow H s seed) (sH : s≤H.n) {y} (init : y∈seed) :
    ∃t,s≤t ∧ t<H.n ∧ y∈F.members t ∧ y∉F.members (t+1) := by
  classical
  have yes : y∈F.members s := by rw [F.initial]; exact init
  have gone : y∉F.members H.n := by
    intro m
    have endLive := (F.placed H.n sH le_rfl).alive m
    simp [H.finish,labels] at endLive
  by_contra! none
  have every : ∀j, s≤j → j≤H.n → y∈F.members j := by
    intro j sj jH
    exact interval_induction (P:=fun t=>y∈F.members t) sj yes
      (fun t lo hi h=>none t lo (by omega) h)
  exact gone (every _ sH le_rfl)

end Follow

theorem receipt_seed {H : Trace κ} (e : H.Receipt) : e.target∈names H e.donor e.donor :=
  List.mem_map.mpr ⟨(e.acquire,e.target),receipt_mem e,rfl⟩

/-- Every target in an adjacent-owner column has a unique first departure.
At an internal exit the actual new durable owner is *exactly* the specified
next owner; transient captures can never skip it. -/
theorem owner_exit {H : Trace κ} {q : OwnerStep} (owned : H.OwnerTransition q)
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
    exact .inr ⟨F.mem_dates.mpr ⟨tH,lo,nm,active,F.shorter_of_loss lo tH hit depart⟩,F.ordinary_mem.mpr ⟨adjacent,e,ex,ey,et⟩⟩
  · exact .inl ⟨lo,tH,hit,depart,i⟩

theorem owner_exit_real {H : Trace κ} {q : OwnerStep} (owned : H.OwnerTransition q)
    (val : q.old<H.n) (pop : H.op q.old=.pop q.old) :
    let F := track H q.old val pop
    ∃t,q.old+1≤t ∧ t<H.n ∧ q.target∈F.members t ∧ q.target∉F.members (t+1) ∧
      (F.BadExit t q.target ∨ (t∈F.dates ∧ (q.next,q.target)∈(F.activeRound t).ordinary)) := by
  obtain ⟨a,eq,name⟩ := owned.old
  apply owner_exit owned
  simpa [←eq,←name] using receipt_seed a

theorem owner_real_bound {H : Trace κ} {q : OwnerStep} (owned : H.OwnerTransition q) :
    q.old<H.n ∧ H.op q.old=.pop q.old := by
  obtain ⟨a,eq,ay⟩ := owned.old
  simpa [←eq] using And.intro a.valid (receipt_donor_pop a)

theorem ordinary_in_release {H : Trace κ} {q : OwnerStep} (v : q.old<H.n)
    (pop : H.op q.old=.pop q.old) {t}
    (d : t∈(track H q.old v pop).dates) (m : (q.next,q.target)∈((track H q.old v pop).activeRound t).ordinary) :
    q∈(release H q.old).ordinary := by
  have yes : q.old<H.n ∧ H.op q.old=.pop q.old := ⟨v,pop⟩
  simp only [release,dite_eq_left yes,releaseOf,Release.ordinary]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨t,d,rfl⟩,
    List.mem_map.mpr ⟨(q.next,q.target),m,by cases q; rfl⟩⟩

theorem transition_by_old_target {H : Trace κ} {a b : OwnerStep}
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
theorem exit_or_ordinary {H : Trace κ} {q : OwnerStep} (owned : H.OwnerTransition q)
    (valid : q.old<H.n) (pop : H.op q.old=.pop q.old)
    (no : q∉(release H q.old).ordinary) :
    ∃t,t<H.n ∧ (track H q.old valid pop).BadExit t q.target := by
  obtain ⟨t,_,h,_,_,bad|⟨date,ordinary⟩⟩ := owner_exit_real owned valid pop
  · exact ⟨t,h,bad⟩
  · exact (no (ordinary_in_release valid pop date ordinary)).elim
end DequeSplay.Relaxed.Cohort
