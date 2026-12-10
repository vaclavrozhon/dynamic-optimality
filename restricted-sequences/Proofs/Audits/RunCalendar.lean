import Audits.CalendarPayments
import Audits.RunTelescope

/-! For each of the three possible delivery slots per physical key,
apply the same literal calendar estimate to its own physical sponsors. -/
namespace DequeRunCalendar
open DequeCalendar DequeOscillator DequePhysicalBin DequeRuns DequeRuns.Table
open DequeGrid.Grid (logHeight)

structure Trace (G : Table) where
  cal : Calendar
  sealing : Sealing cal
  dates : Nat→List Nat
  parent : Nat→Nat
  farKnown : ∀x<G.n,∀t,cal.far x t→t∈dates x
  siblings : ∀a<3*G.n,∀b<3*G.n,∀t,a%3=b%3→parent a=parent b→
    cal.birth (a/3)<t→t<cal.death (a/3)→cal.birth (b/3)<t→t<cal.death (b/3)→a/3=b/3
  delivered : ∀a<3*G.n,∀z∈G.row a,G.interior a z→∃v : Entry cal,
    v.row=parent a ∧ v.key=z ∧ cal.birth (a/3)<v.date ∧ v.date<cal.death (a/3)

namespace Trace

def activity {G : Table} (s : Trace G) (x : Nat) := (s.dates x).length

private def sample {G : Table} (s : Trace G) := G.rawEdges.filter (fun e=>
  G.interior e.1 e.2 && decide (logHeight s.activity e.2≤logHeight s.activity (e.1/3)))

private def select (xs : List (Nat×Nat)) (i : Nat) :=
  xs.filter (fun e=>decide (e.1%3=i))

private def owner (e : Nat×Nat) := (e.1/3,e.2)

private theorem membership {G : Table} {s : Trace G} {a z i : Nat}
    (e : (a,z)∈select s.sample i) :
    a<3*G.n ∧ z∈G.row a ∧ G.interior a z ∧
    logHeight s.activity z≤logHeight s.activity (a/3) ∧ a%3=i := by
  obtain ⟨all,mode⟩ := List.mem_filter.mp e
  obtain ⟨raw,flags⟩ := List.mem_filter.mp all
  obtain ⟨p,h⟩ := Table.raw_mem.mp raw
  obtain ⟨inner,rk⟩ := Bool.and_eq_true_iff.mp flags
  exact ⟨p,h,inner,of_decide_eq_true rk,of_decide_eq_true mode⟩

private def sheet {G : Table} (s : Trace G) (i : Nat) (hi : i<3) :
    DequeCalendarPayments.Sheet G.n where
  cal := s.cal
  sealing := s.sealing
  dates := s.dates
  parent p := s.parent (3*p+i)
  sampled := ((select s.sample i).map owner)
  distinct := by
    have nd : (select s.sample i).Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup G.raw_nodup)
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    rintro ⟨a,x⟩ ⟨b,y⟩ rega regb ne same
    have mods := (membership rega).2.2.2.2
    have modt := (membership regb).2.2.2.2
    have both := Prod.mk.inj same
    change a/3=b/3 ∧ x=y at both
    apply ne; exact Prod.ext (by omega) both.2
  sample_info := by
    intro p z use
    obtain ⟨⟨a,x⟩,e,eq⟩ := List.mem_map.mp use
    change (a/3,x)=(p,z) at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨bound,mem,_,level,_⟩ := membership e
    exact ⟨by omega,G.rowBound a bound z mem,level⟩
  farKnown := s.farKnown
  siblings := by
    intro p pn q qn t same pb pd qb qd
    have idp : (3*p+i)/3=p := by omega
    have idq : (3*q+i)/3=q := by omega
    have x := s.siblings (3*p+i) (by omega) (3*q+i) (by omega) t (by omega) same
    simp only [idp,idq] at x
    exact x pb pd qb qd
  delivered := by
    intro p z use
    obtain ⟨⟨a,x⟩,e,eq⟩ := List.mem_map.mp use
    change (a/3,x)=(p,z) at eq
    obtain ⟨rfl,rfl⟩ := eq
    obtain ⟨bound,mem,inner,_,md⟩ := membership e
    have key : 3*(a/3)+i=a := by omega
    rw [key]
    exact s.delivered a bound z mem inner

private theorem partition (xs : List (Nat×Nat)) : xs.length=
    (select xs 0).length+(select xs 1).length+(select xs 2).length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have one : e.1%3=0 ∨ e.1%3=1 ∨ e.1%3=2 := by omega
    rcases one with a|a|a <;> simp [select,List.filter,a] at ih ⊢ <;> omega

abbrev price := DequeCalendarPayments.Sheet.price

/-- All non-growing incidences of the three-run array have linear
total cardinality, including the two endpoint exceptions in each row. -/
theorem nongrowth {G : Table} (s : Trace G) :
    G.mass (Table.nonGrowth (logHeight s.activity))≤18*G.n+3*((2+price)*G.heightSum s.activity) := by
  have mode (i : Nat) (hi : i<3) : (select s.sample i).length ≤
      4*G.n+(2+price)*G.heightSum s.activity := by
    have fee := (s.sheet i hi).budget
    change ((select s.sample i).map owner).length≤4*G.n+(2+price)*G.heightSum s.activity at fee
    simpa only [List.length_map] using fee
  have a := mode 0 (by decide)
  have b := mode 1 (by decide)
  have c := mode 2 (by decide)
  have parts := partition s.sample
  have rest := G.interior_loss (fun a z=>decide (logHeight s.activity z≤logHeight s.activity (a/3)))
  simp only [decide_eq_true_eq] at rest
  change G.mass (Table.nonGrowth (logHeight s.activity))≤6*G.n+s.sample.length at rest
  omega

end Trace
end DequeRunCalendar
