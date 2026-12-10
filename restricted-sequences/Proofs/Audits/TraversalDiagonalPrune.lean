module
public import Std

@[expose] public section

/-! Uniform arithmetic for coefficient-one bottom cuts. The first row of
the table may be the MWYZ α₁. The hypotheses expose exactly the local
pruning and scalar properties used in the paper proof. -/
namespace DequeTraversal.DiagonalPrune

def total (xs : List T) (f : T → Nat) := (xs.map f).sum

structure Costs (T : Type) where
  size : T → Nat
  forks : T → Nat
  inc : T → Nat
  price : Nat
  cut : ∀ x t, 1 ≤ t → t < forks x →
    ∃ (high : T) (bottom : List T),
      size high + total bottom size = size x ∧
      forks high * (t+1) ≤ forks x ∧
      total bottom forks ≤ forks x ∧
      (∀ y ∈ bottom, forks y ≤ t) ∧
      inc x ≤ total bottom inc + price * (size high + forks x + inc high)

structure Rows where
  row : Nat → Nat → Nat
  mono : ∀ j {x y}, x ≤ y → row j x ≤ row j y
  smaller : ∀ j x, 4 < x → row j x < x
  positive : ∀ j x, 1 ≤ row j x
  next : ∀ j x, 4 < x → row (j+1) x = row (j+1) (row j x) + 1

private theorem total_bound (xs : List T) (inc size forks : T → Nat) (C t : Nat)
    (h : ∀ y ∈ xs, inc y ≤ C * (size y + forks y * t)) :
    total xs inc ≤ C * (total xs size + total xs forks * t) := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih =>
    have hy := h y List.mem_cons_self
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [total, List.map_cons, List.sum_cons] at *
    simp only [Nat.add_mul, Nat.mul_add] at *
    omega

private theorem mul_forks (x t h : Nat) (bound : h*(t+1) ≤ x) : h ≤ x := by
  rw [Nat.mul_add, Nat.mul_one] at bound
  omega

theorem one_step {T : Type} (P : Costs T) (R : Rows) (j D A : Nat) (dpos : 1 ≤ D)
    (price : 2 * P.price ≤ A)
    (base : ∀ x, P.forks x ≤ 4 → P.inc x ≤ A * P.size x)
    (prev : ∀ x, P.inc x ≤ D * (P.size x + P.forks x * R.row j (P.forks x))) :
    ∀ x, P.inc x ≤ (A*D) * (P.size x + P.forks x * R.row (j+1) (P.forks x)) := by
  let bound := fun d => ∀ x, P.forks x = d →
    P.inc x ≤ (A*D) * (P.size x + d * R.row (j+1) d)
  have all : ∀ d, bound d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x hx
      by_cases small : d ≤ 4
      · have q := base x (hx ▸ small)
        have a : A ≤ A*D := by simpa using Nat.mul_le_mul_left A dpos
        exact Nat.le_trans q (Nat.mul_le_mul a (by omega))
      · have big : 4 < d := by omega
        let t := R.row j d
        have smaller : t < d := R.smaller j d big
        obtain ⟨H,B,sz,bh,bs,subs,cut⟩ :=
          P.cut x t (R.positive j d) (hx ▸ smaller)
        rw [hx] at bh bs cut
        have high_small := mul_forks d t (P.forks H) bh
        have high_row : R.row j (P.forks H) ≤ t := R.mono j high_small
        have high_prod : P.forks H * R.row j (P.forks H) ≤ d :=
          Nat.le_trans (Nat.mul_le_mul_left _ (by omega : R.row j (P.forks H) ≤ t+1)) bh
        have high_cost := Nat.le_trans (prev H)
          (Nat.mul_le_mul_left D (Nat.add_le_add_left high_prod (P.size H)))
        have bc : ∀ y ∈ B, P.inc y ≤ (A*D) * (P.size y + P.forks y * R.row (j+1) t) := by
          intro y hy
          have sy := subs y hy
          have h := ih (P.forks y) (by omega) y rfl
          exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left
            (Nat.mul_le_mul_left _ (R.mono (j+1) sy)) _))
        have bsum := total_bound B P.inc P.size P.forks (A*D) (R.row (j+1) t) bc
        have bsum' := Nat.le_trans bsum (Nat.mul_le_mul_left (A*D) (Nat.add_le_add_left
          (Nat.mul_le_mul_right (R.row (j+1) t) bs) (total B P.size)))
        have overhead : P.price * (P.size H + d + P.inc H) ≤
            (A*D) * (P.size H + d) := by
          let u := P.size H + d
          have u_le : u ≤ D*u := by simpa using Nat.mul_le_mul_right u dpos
          have in_le : P.inc H ≤ D*u := high_cost
          have top : u + P.inc H ≤ 2 * (D*u) := by omega
          calc
            _ ≤ P.price * (2*(D*u)) := Nat.mul_le_mul_left _ top
            _ = (2*P.price)*D*u := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ ≤ (A*D)*u := Nat.mul_le_mul_right u (Nat.mul_le_mul_right D price)
        have joint := Nat.le_trans cut (Nat.add_le_add bsum' overhead)
        rw [R.next j d big]
        change P.inc x ≤ A*D * (P.size x + d * (R.row (j+1) t + 1))
        rw [← sz]
        simp only [Nat.mul_add, Nat.mul_one] at joint ⊢
        omega
  intro x
  exact all (P.forks x) x rfl

theorem uniform {T : Type} (P : Costs T) (R : Rows) (C A : Nat) (cpos : 1 ≤ C)
    (apos : 1 ≤ A) (price : 2*P.price ≤ A)
    (small : ∀ x, P.forks x ≤ 4 → P.inc x ≤ A * P.size x)
    (start : ∀ x, P.inc x ≤ C * (P.size x + P.forks x * R.row 0 (P.forks x))) :
    ∀ j x, P.inc x ≤ (C*A^j) * (P.size x + P.forks x * R.row j (P.forks x)) := by
  intro j
  induction j with
  | zero => simpa using start
  | succ j ih =>
    have pos : 1 ≤ C*A^j := Nat.mul_pos cpos (Nat.pow_pos apos)
    have step := one_step P R j (C*A^j) A pos price small ih
    simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using step

theorem diagonal {T : Type} (P : Costs T) (R : Rows) (C A : Nat)
    (estimate : ∀ j x, P.inc x ≤ (C*A^j)*(P.size x + P.forks x * R.row j (P.forks x)))
    (level : Nat → Nat) (atLevel : ∀ d, R.row (level d) d ≤ 2)
    (forks_le : ∀ x, P.forks x ≤ P.size x) (x : T) :
    P.inc x ≤ (3*C*A^(level (P.forks x))) * P.size x := by
  have e := estimate (level (P.forks x)) x
  have f := Nat.mul_le_mul (forks_le x) (atLevel (P.forks x))
  have q : P.size x + P.forks x * R.row (level (P.forks x)) (P.forks x) ≤ 3*P.size x := by omega
  calc
    _ ≤ (C*A^(level (P.forks x)))*(3*P.size x) := Nat.le_trans e (Nat.mul_le_mul_left _ q)
    _ = _ := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

#print axioms uniform
#print axioms diagonal
end DequeTraversal.DiagonalPrune
