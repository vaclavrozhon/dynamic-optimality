import Std

/-! A literal rank-time execution of Greedy split with independent lowered
initial thresholds. Source ranks are a permutation of the dictionary.
Input heights are nonpositive. New rows receive strictly increasing positive
stamps. Visibility and every subsequent height are computed from this data. -/
namespace DequeTraversal

structure Trace (n : Nat) where
  src : Nat → Nat
  src_bound : ∀ t, t < n → src t < n
  src_inj : ∀ t u, t < n → u < n → src t = src u → t = u
  src_surj : ∀ x, x < n → ∃ t, t < n ∧ src t = x
  initial : Nat → Int
  initial_le : ∀ x, initial x ≤ 0
  leftCut : Nat → Int
  rightCut : Nat → Int

def stamp (t : Nat) : Int := (t : Int) + 1

namespace Trace
variable {n : Nat} (A : Trace n)

def Live (t k : Nat) : Prop := k < n ∧ ∀ v, v < t → A.src v ≠ k

def Reach (t x y : Nat) : Prop :=
  ∀ k, min x y ≤ k → k ≤ max x y → A.Live t k

def Mark (t : Nat) (h : Nat → Int) (y : Nat) : Prop :=
  t < n ∧ A.Reach t (A.src t) y ∧
    (y = A.src t ∨
     (A.src t < y ∧ min (A.rightCut t) (h (A.src t)) < h y ∧
       ∀ z, A.src t < z → z < y → h z < h y) ∨
     (y < A.src t ∧ min (A.leftCut t) (h (A.src t)) < h y ∧
       ∀ z, y < z → z < A.src t → h z < h y))

noncomputable def before : Nat → Nat → Int
  | 0 => A.initial
  | t+1 => fun y => open Classical in
      if A.Mark t (before t) y then stamp t else before t y

def Hit (t y : Nat) : Prop := A.Mark t (A.before t) y

theorem live_mono {t u k} (h : A.Live u k) (le : t ≤ u) : A.Live t k :=
  ⟨h.1, fun v hv => h.2 v (by omega)⟩

theorem live_succ {t k} (h : A.Live t k) (e : A.src t ≠ k) : A.Live (t+1) k := by
  refine ⟨h.1, fun v hv => ?_⟩
  by_cases eq : v=t
  · simpa [eq] using e
  · exact h.2 v (by omega)

theorem source_live {t} (valid : t<n) : A.Live t (A.src t) :=
  ⟨A.src_bound t valid, fun v hv he => by
    have := A.src_inj v t (by omega) valid he
    omega⟩

theorem hit_time {t y} (h : A.Hit t y) : t<n := h.1

theorem hit_reach {t y} (h : A.Hit t y) : A.Reach t (A.src t) y := h.2.1

theorem hit_live {t y} (h : A.Hit t y) : A.Live t y :=
  A.hit_reach h y (Nat.min_le_right ..) (Nat.le_max_right ..)

theorem hit_source {t} (h : t<n) : A.Hit t (A.src t) :=
  ⟨h, by
    intro k lo hi; have : k = A.src t := by omega
    simpa [this] using A.source_live h, Or.inl rfl⟩

theorem hit_strict_interior {t y z} (h : A.Hit t y)
    (lo : min (A.src t) y < z) (hi : z < max (A.src t) y) :
    A.before t z < A.before t y := by
  rcases h.2.2 with eq | ⟨d,_,rec⟩ | ⟨d,_,rec⟩
  · omega
  · exact rec z (by omega) (by omega)
  · exact rec z (by omega) (by omega)

theorem stamp_of_hit {t y} (h : A.Hit t y) : A.before (t+1) y = stamp t := by
  change A.Mark t (A.before t) y at h
  simp [before,h]

theorem no_update {t y} (h : ¬A.Hit t y) : A.before (t+1) y = A.before t y := by
  change ¬A.Mark t (A.before t) y at h
  simp [before,h]

theorem before_le_stamp (t y : Nat) : A.before t y < stamp t := by
  induction t with
  | zero => have := A.initial_le y; simpa [before, stamp] using (show A.initial y < 1 by omega)
  | succ t ih =>
    by_cases h : A.Hit t y
    · rw [A.stamp_of_hit h]; unfold stamp; omega
    · rw [A.no_update h]; unfold stamp at *; omega

theorem before_step_le (t y : Nat) : A.before t y ≤ A.before (t+1) y := by
  by_cases h : A.Hit t y
  · rw [A.stamp_of_hit h]; exact Int.le_of_lt (A.before_le_stamp t y)
  · rw [A.no_update h]; exact Int.le_refl _

theorem before_mono {t u} (le : t≤u) (y : Nat) : A.before t y ≤ A.before u y := by
  induction u with
  | zero => have := Nat.eq_zero_of_le_zero le; subst t; exact Int.le_refl _
  | succ u ih =>
    by_cases eq : t=u+1
    · subst t; exact Int.le_refl _
    · exact Int.le_trans (ih (by omega)) (A.before_step_le u y)

theorem old_stamp {t u y} (hit : A.Hit t y) (lt : t<u) : stamp t ≤ A.before u y :=
  A.stamp_of_hit hit ▸ A.before_mono (show t+1≤u by omega) y

theorem unhit_constant {t u y} (le : t≤u)
    (skip : ∀v,t≤v→v<u→¬A.Hit v y) : A.before u y = A.before t y := by
  induction u with
  | zero => have := Nat.eq_zero_of_le_zero le; subst t; rfl
  | succ u ih =>
    by_cases eq : t=u+1
    · subst t; rfl
    · rw [A.no_update (skip u (by omega) (by omega)), ih (by omega) (fun v l h => skip v l (by omega))]

theorem fresh_right {t y} (tvalid : t<n) (d : A.src t<y) (reach : A.Reach t (A.src t) y)
    (cold : ∀z,A.src t≤z→z<y→A.before t z<A.before t y) : A.Hit t y :=
  ⟨tvalid,reach,Or.inr (Or.inl ⟨d,Int.lt_of_le_of_lt (Int.min_le_right ..) (cold _ (Nat.le_refl _) d),
    fun z lo hi => cold z (by omega) hi⟩)⟩

theorem fresh_left {t y} (tvalid : t<n) (d : y<A.src t) (reach : A.Reach t (A.src t) y)
    (cold : ∀z,y<z→z≤A.src t→A.before t z<A.before t y) : A.Hit t y :=
  ⟨tvalid,reach,Or.inr (Or.inr ⟨d,Int.lt_of_le_of_lt (Int.min_le_right ..) (cold _ d (Nat.le_refl _)),
    fun z lo hi => cold z lo (by omega)⟩)⟩

end Trace
end DequeTraversal
