import Audits.CalendarPayments

/-! Literal non-growing spatial grid incidences are paid by dyadic
physical near rows. The final theorem combines the two-way telescope
and the separate per-level sparse turn receipt. -/

namespace DequeRawCalendar
open DequeCalendar DequeOscillator DequePhysicalBin DequeGrid DequeGrid.Grid
open DequeTransport.Trace

/-- For each genuine interior raw adjacency, the target's true most recent
FAR at the sponsor's parent pop belongs to the sponsor's lifetime. Distinct
siblings have disjoint open lifetimes. -/
structure Trace (G : Grid) where
  cal : Calendar
  sealing : Sealing cal
  dates : Nat→List Nat
  parent : Nat→Nat
  farKnown : ∀x<G.n,∀t,cal.far x t→t∈dates x
  siblings : ∀p<G.n,∀q<G.n,∀t,parent p=parent q→cal.birth p<t→t<cal.death p→
    cal.birth q<t→t<cal.death q→p=q
  delivered : ∀p<G.n,∀z∈G.row p,G.interior p z→∃v : Entry cal,
    v.row=parent p ∧ v.key=z ∧ cal.birth p<v.date ∧ v.date<cal.death p

namespace Trace

def activity {G : Grid} (s : Trace G) (x : Nat) := (s.dates x).length

def sampled {G : Grid} (s : Trace G) := G.rawEdges.filter (fun e=>
  G.interior e.1 e.2 && decide (logHeight s.activity e.2≤logHeight s.activity e.1))

private theorem sample_spec {G : Grid} {s : Trace G} {p z : Nat} (use : (p,z)∈s.sampled) :
    p<G.n ∧ z∈G.row p ∧ G.interior p z ∧ logHeight s.activity z≤logHeight s.activity p := by
  obtain ⟨raw,flag⟩ := List.mem_filter.mp use
  exact ⟨(raw_mem.mp raw).1,(raw_mem.mp raw).2,(Bool.and_eq_true_iff.mp flag).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp flag).2⟩

private def sheet {G : Grid} (s : Trace G) : DequeCalendarPayments.Sheet G.n where
  cal := s.cal
  sealing := s.sealing
  dates := s.dates
  parent := s.parent
  sampled := s.sampled
  distinct := List.filter_sublist.nodup G.raw_nodup
  sample_info := by
    intro p z use
    obtain ⟨ps,mem,_,levels⟩ := sample_spec use
    exact ⟨ps,G.rowBound p ps z mem,levels⟩
  farKnown := s.farKnown
  siblings := s.siblings
  delivered := by
    intro p z use
    obtain ⟨ps,mem,inner,_⟩ := sample_spec use
    exact s.delivered p ps z mem inner

abbrev price := DequeCalendarPayments.Sheet.price

/-- The exceptional non-growing raw adjacencies have linear cardinality.
The argument keeps all interior edges and uses two endpoints per sponsor. -/
theorem nongrowth {G : Grid} (s : Trace G) :
    G.mass (nonGrowth (logHeight s.activity))≤6*G.n+(2+price)*G.heightSum s.activity := by
  have main := s.sheet.budget
  change s.sampled.length≤4*G.n+(2+price)*G.heightSum s.activity at main
  have ordinary := G.interior_loss (fun p z=>decide (logHeight s.activity z≤logHeight s.activity p))
  simp only [decide_eq_true_eq] at ordinary
  change G.mass (nonGrowth (logHeight s.activity))≤2*G.n+s.sampled.length at ordinary
  omega

/-- Linear size of the entire literal raw graph from the common local
calendar input and the sparse high-to-low turn theorem. -/
theorem linear {G : Grid} (s : Trace G) (C : Nat)
    (slab : ∀t,0<t→(G.turnSites (logHeight s.activity) t).length≤
      C*(2^t+1)*(G.highKeys (logHeight s.activity) t).length) :
    G.rawSize≤14*G.n+(6+2*price+3*C)*G.heightSum s.activity := by
  have raw := G.linear_from_receipts s.activity C slab
  have ordinary := s.nongrowth
  rw [Nat.add_mul] at ordinary
  simp only [Nat.add_mul,Nat.mul_assoc] at raw ⊢
  omega

end Trace
end DequeRawCalendar
