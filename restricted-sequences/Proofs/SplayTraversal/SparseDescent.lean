import SplayTraversal.SparseGeometry
/-! The first request in either genuine daughter inherits every physical
key of that daughter, including dictionary names never requested. -/
namespace SplayTraversal.Physical
open Finset
noncomputable section
variable {m : Nat} {w : Fin m→Nat}

theorem prior_not_current (inj : Function.Injective w) {v i : Fin m} (vi : v < i) :
    ¬ InComponent w i (w v) := by
  intro yes
  have neq : w v≠w i:=fun eq=>vi.ne (inj eq)
  rcases lt_or_gt_of_ne neq with h|h
  · exact (lt_irrefl _) (yes.1 v vi h)
  · exact (lt_irrefl _) (yes.2 v vi h)

def SameDaughter (a b p : Nat) := (a<p ∧ b<p) ∨ (p<a ∧ p<b)

theorem first_daughter {i t : Fin m} (_it : i<t) (inj : Function.Injective w)
    (tIn : InComponent w i (w t)) {y : Nat} (yIn : InComponent w i y)
    (same : SameDaughter y (w t) (w i))
    (first : ∀v : Fin m,i<v → v<t → InComponent w i (w v) → ¬SameDaughter (w v) (w t) (w i)) :
    InComponent w t y := by
  have forbid (v : Fin m) (vt : v<t)
      (between : (y≤w v ∧ w v≤w t) ∨ (w t≤w v ∧ w v≤y)) : False := by
    have vIn : InComponent w i (w v) := by
      rcases between with ⟨a,b⟩|⟨a,b⟩
      · exact component_convex yIn tIn a b
      · exact component_convex tIn yIn a b
    have vSame : SameDaughter (w v) (w t) (w i) := by
      rcases same with ⟨a,b⟩|⟨a,b⟩ <;> rcases between with ⟨c,d⟩|⟨c,d⟩
      · exact .inl ⟨d.trans_lt b,b⟩
      · exact .inl ⟨d.trans_lt a,b⟩
      · exact .inr ⟨a.trans_le c,b⟩
      · exact .inr ⟨b.trans_le c,b⟩
    rcases lt_trichotomy v i with older|now|later
    · exact prior_not_current inj older vIn
    · subst v
      rcases vSame with h|h <;> exact (lt_irrefl _) h.1
    · exact first v later vt vIn vSame
  constructor
  · intro v vt below
    exact lt_of_not_ge (fun bad=>forbid v vt (.inl ⟨bad,below.le⟩))
  · intro v vt above
    exact lt_of_not_ge (fun bad=>forbid v vt (.inr ⟨above.le,bad⟩))

def daughterDates (w : Fin m→Nat) (i : Fin m) (y : Nat) : Finset (Fin m) := by
  classical
  exact univ.filter (fun j=>i<j ∧ InComponent w i (w j) ∧ SameDaughter y (w j) (w i))

theorem next_daughter {i : Fin m} (inj : Function.Injective w) {y : Nat}
    (yIn : InComponent w i y) (existsDate : (daughterDates w i y).Nonempty) :
    ∃t : Fin m,i<t ∧ InComponent w t y := by
  classical
  let T:=daughterDates w i y
  let j:=T.min' existsDate
  have mem : j∈T:=T.min'_mem existsDate
  obtain ⟨ij,atI,same⟩:= (mem_filter.1 mem).2
  refine ⟨j,ij,first_daughter ij inj atI yIn same ?_⟩
  intro v iv vj vIn vSide
  have eqSide : SameDaughter y (w v) (w i) := by
    rcases same with ⟨yp,jp⟩|⟨yp,jp⟩ <;> rcases vSide with ⟨vp,jp'⟩|⟨vp,jp'⟩
    · exact .inl ⟨yp,vp⟩
    · omega
    · omega
    · exact .inr ⟨yp,vp⟩
  exact (T.min'_le v (mem_filter.2 ⟨mem_univ _,iv,vIn,eqSide⟩)).not_gt vj

#print axioms next_daughter
end
end SplayTraversal.Physical
