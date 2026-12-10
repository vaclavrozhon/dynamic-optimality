import SplayLaminar.MixedLossRecontact

/-! Universal piece pairs for a true loss and its immediately next fresh contact.
The donor piece keeps its original rank identifier on promotion. -/
namespace SplayLaminar.Mixed.Execution
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable (H : Execution)

/-- Pieces are identified by their top input keys. -/
structure LossLayout where
  roots : Finset Nat
  parent : Nat → Nat
  cut : Nat → Nat
  level : Nat → Nat
  inside : Nat → Finset Nat
  owner : Fin H.dates → Nat

variable {H}
namespace LossLayout
variable (P : LossLayout H)

/-- An actual gap which crosses entry to the parent of the column. -/
structure Crossing (a u : Nat) where
  donor : Fin H.dates
  receipt : Fin H.dates
  target : Nat
  next : H.Recontact donor receipt target
  lost : H.Lost donor target
  fresh : ¬ H.old receipt.val target
  issuer : P.owner donor = a
  member : target ∈ P.inside u
  before : donor.val < P.cut (P.parent u)
  after : P.cut (P.parent u) ≤ receipt.val

def Mark (a u : Nat) : Prop :=
  a ∈ P.roots ∧ u ∈ P.roots ∧ (a = P.parent u ∨ Nonempty (P.Crossing a u))

def marks (j : Nat) : Finset (Nat × Nat) :=
  (P.roots ×ˢ P.roots).filter fun x => P.level x.2 = j ∧
    (x.1 = P.parent x.2 ∨ Nonempty (P.Crossing x.1 x.2))

@[simp] theorem mem_marks {a u j : Nat} :
    (a,u) ∈ P.marks j ↔ P.Mark a u ∧ P.level u = j := by
  simp only [marks, Finset.mem_filter, Finset.mem_product, Mark]
  tauto

/-- The partition consequences needed for promoting universal marks.
The last clause uses freshness: an earlier source that hit this key is
on the input ancestor chain, and is either in the parent piece or above it. -/
structure Nested : Prop where
  parent_mem : ∀ {u}, u ∈ P.roots → P.parent u ∈ P.roots
  parent_level : ∀ {u}, u ∈ P.roots → P.parent u ≠ u → P.level u < P.level (P.parent u)
  parent_first : ∀ {u}, u ∈ P.roots → P.parent u = u → P.cut u = 0
  earlier : ∀ {u}, u ∈ P.roots → P.cut (P.parent u) ≤ P.cut u
  includes : ∀ {u}, u ∈ P.roots → P.inside u ⊆ P.inside (P.parent u)
  ancestor : ∀ {u}, u ∈ P.roots → ∀ (i v : Fin H.dates) (y : Nat),
    H.Recontact i v y → ¬ H.old v.val y → y ∈ P.inside u →
    i.val < P.cut u → P.owner i ≠ P.parent u → i.val < P.cut (P.parent u)

/-- Elementary geometry of the top keys of the original pieces. -/
structure Coordinates : Prop where
  bound : ∀ {a}, a ∈ P.roots → P.cut a < H.dates+1
  inject : Set.InjOn P.cut P.roots
  separate : ∀ {u v y}, u ∈ P.roots → v ∈ P.roots → P.level u = P.level v →
    y ∈ P.inside u → y ∈ P.inside v → u = v


variable {P}
theorem promote (nest : P.Nested) {a u : Nat} (q : P.Mark a u)
    (proper : a ≠ P.parent u) :
    P.Mark a (P.parent u) ∧ P.level u < P.level (P.parent u) := by
  obtain ⟨ar,ur,alt⟩ := q
  obtain ⟨w⟩ := alt.resolve_left proper
  have d := nest.parent_mem ur
  have real : P.parent u ≠ u := by
    intro h
    have z := nest.parent_first ur h
    have before := w.before
    rw [h,z] at before
    omega
  refine ⟨⟨ar,d,?_⟩,nest.parent_level ur real⟩
  by_cases immediate : a = P.parent (P.parent u)
  · exact Or.inl immediate
  right
  have mem := nest.includes ur w.member
  have earlier := nest.ancestor d w.donor w.receipt w.target w.next w.fresh mem w.before
    (by simpa only [w.issuer] using immediate)
  exact ⟨{ w with member := mem, before := earlier, after := (nest.earlier d).trans w.after }⟩

/-- A cut is immediately preceded and followed by at most one contact gap on a key. -/
theorem same_gap {i v i' v' : Fin H.dates} {y t : Nat}
    (a : H.Recontact i v y) (b : H.Recontact i' v' y)
    (h₁ : i.val < t) (h₂ : t ≤ v.val) (h₃ : i'.val < t) (h₄ : t ≤ v'.val) :
    i = i' ∧ v = v' := by
  have d : i = i' := by
    rcases lt_trichotomy i i' with ht|he|ht
    · exact (a.missed i' ht (show i'.val < v.val by omega) b.first).elim
    · exact he
    · exact (b.missed i ht (show i.val < v'.val by omega) a.first).elim
  subst i'
  constructor
  · rfl
  rcases lt_trichotomy v v' with ht|he|ht
  · exact (b.missed v a.lt ht a.second).elim
  · exact he
  · exact (a.missed v' b.lt ht b.second).elim

theorem Crossing.same_target {a u a' u' : Nat}
    (w : P.Crossing a u) (v : P.Crossing a' u') (same : w.target = v.target)
    (cut : P.cut (P.parent u) = P.cut (P.parent u')) :
    w.donor = v.donor ∧ w.receipt = v.receipt ∧ a = a' := by
  obtain ⟨x,y⟩ := same_gap w.next (same ▸ v.next) w.before w.after
    (cut ▸ v.before) (cut ▸ v.after)
  exact ⟨x,y,w.issuer.symm.trans (x ▸ v.issuer)⟩

end LossLayout
end
end SplayLaminar.Mixed.Execution
