import SplaySplit.PerturbedLossSites

/-! Parent tables use actual losing contact gaps in the supplied row log.
The static piece fields are independent of any ordinary-access history.
Concrete geometric split calendars are constructed in GeometricCalendar. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

structure Calendar {n : Nat} (rows : Fin n → Row) where
  roots : Finset Nat
  parent : Nat → Nat
  cut : Nat → Nat
  level : Nat → Nat
  inside : Nat → Finset Nat
  owner : Fin n → Nat

namespace Calendar
variable {n : Nat} {rows : Fin n → Row} (P : Calendar rows)

structure Crossing (a u : Nat) where
  site : LossSite rows
  issuer : P.owner site.donor = a
  member : site.target ∈ P.inside u
  before : site.donor.val < P.cut (P.parent u)
  after : P.cut (P.parent u) ≤ site.receiver.val

namespace Crossing
variable {P}
def donor {a u : Nat} (w : P.Crossing a u) := w.site.donor
def receipt {a u : Nat} (w : P.Crossing a u) := w.site.receiver
def target {a u : Nat} (w : P.Crossing a u) := w.site.target
theorem next {a u : Nat} (w : P.Crossing a u) : ContactLog.Contact rows w.donor w.receipt w.target :=
  w.site.contact
theorem lost {a u : Nat} (w : P.Crossing a u) :
    w.target ∈ (rows w.donor).packing.losses := w.site.lost
end Crossing

def Mark (a u : Nat) : Prop :=
  a ∈ P.roots ∧ u ∈ P.roots ∧ (a = P.parent u ∨ Nonempty (P.Crossing a u))

def marks (j : Nat) : Finset (Nat × Nat) :=
  (P.roots ×ˢ P.roots).filter (fun x => P.level x.2 = j ∧
    (x.1 = P.parent x.2 ∨ Nonempty (P.Crossing x.1 x.2)))

@[simp] theorem mem_marks {a u j : Nat} :
    (a, u) ∈ P.marks j ↔ P.Mark a u ∧ P.level u = j := by
  simp only [marks, mem_filter, mem_product, Mark]
  tauto

structure Nested : Prop where
  parent_mem : ∀ {u}, u ∈ P.roots → P.parent u ∈ P.roots
  parent_level : ∀ {u}, u ∈ P.roots → P.parent u ≠ u → P.level u < P.level (P.parent u)
  parent_first : ∀ {u}, u ∈ P.roots → P.parent u = u → P.cut u = 0
  earlier : ∀ {u}, u ∈ P.roots → P.cut (P.parent u) ≤ P.cut u
  includes : ∀ {u}, u ∈ P.roots → P.inside u ⊆ P.inside (P.parent u)
  ancestor : ∀ {u}, u ∈ P.roots → ∀ s : LossSite rows, s.target ∈ P.inside u →
    s.donor.val < P.cut u → P.owner s.donor ≠ P.parent u →
      s.donor.val < P.cut (P.parent u)

structure Coordinates : Prop where
  bound : ∀ {a}, a ∈ P.roots → P.cut a < n + 1
  inject : Set.InjOn P.cut P.roots
  separate : ∀ {u v y}, u ∈ P.roots → v ∈ P.roots → P.level u = P.level v →
    y ∈ P.inside u → y ∈ P.inside v → u = v

variable {P}

theorem promote (nest : P.Nested) {a u : Nat} (q : P.Mark a u) (proper : a ≠ P.parent u) :
    P.Mark a (P.parent u) ∧ P.level u < P.level (P.parent u) := by
  obtain ⟨ar, ur, alt⟩ := q
  obtain ⟨w⟩ := alt.resolve_left proper
  have parent := nest.parent_mem ur
  have different : P.parent u ≠ u := by
    intro eq
    have zero := nest.parent_first ur eq
    have before := w.before
    rw [eq, zero] at before
    omega
  refine ⟨⟨ar, parent, ?_⟩, nest.parent_level ur different⟩
  by_cases immediate : a = P.parent (P.parent u)
  · exact .inl immediate
  right
  have member := nest.includes ur w.member
  have before := nest.ancestor parent w.site member w.before (by simpa only [w.issuer] using immediate)
  exact ⟨{ w with member := member, before := before, after := (nest.earlier parent).trans w.after }⟩

theorem Crossing.same_target {a u b v : Nat} (w : P.Crossing a u) (z : P.Crossing b v)
    (same : w.target = z.target) (cut : P.cut (P.parent u) = P.cut (P.parent v)) :
    w.donor = z.donor ∧ w.receipt = z.receipt ∧ a = b := by
  have sites : w.site = z.site := LossSite.eq_at_cut same w.before w.after
    (by simpa only [cut] using z.before) (by simpa only [cut] using z.after)
  refine ⟨congrArg LossSite.donor sites, congrArg LossSite.receiver sites, ?_⟩
  exact w.issuer.symm.trans ((congrArg (fun s => P.owner s.donor) sites).trans z.issuer)

end Calendar
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.Calendar.promote
#print axioms SplaySplit.Perturbed.Calendar.Crossing.same_target
