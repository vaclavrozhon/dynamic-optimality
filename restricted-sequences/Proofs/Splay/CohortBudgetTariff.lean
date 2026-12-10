import Mathlib.Tactic

/-! Uniform arithmetic for early exclusions and active-round endpoints. -/
namespace DequeSplay.CohortBudget

private theorem cube_cost (n : Nat) : (n+1)^3 ≤ 64 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases small : n<3
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n-3,by omega⟩
      have step : (3+k+1+1)^3 ≤ 2*(3+k+1)^3 := by nlinarith [Nat.zero_le (k^2),Nat.zero_le (k^3)]
      calc
        _ ≤ 2*(3+k+1)^3 := step
        _ ≤ 2*(64*2^(3+k)) := Nat.mul_le_mul_left 2 ih
        _ = _ := by rw [pow_succ]; ring

/-- For any requested constant coefficient of endpoint error, its depth times
the number of active rounds costs one copy of the child population and a
constant times the sponsor's actual promotion budget. -/
theorem round_tariff (A F d h : Nat) (height : 2^h ≤ 1+F) :
    A*(1+h)*(2+(1+d).log2) ≤ d+(A*(128*A+256)+1)*(1+F) := by
  let l := (1+d).log2
  have floor : 2^l ≤ 1+d := Nat.log2_self_le (by omega)
  have hl : h+1 ≤ 1+F := by have := Nat.lt_two_pow_self (n:=h); omega
  change A*(1+h)*(2+l) ≤ _
  by_cases small : l ≤ h
  · have quad : (h+1)*(h+2) ≤ 2*(h+1)^3 := by nlinarith [Nat.zero_le (h^2),Nat.zero_le (h^3)]
    have h1 : (1+h)*(2+l) ≤ 128*(1+F) := by
      calc
        _ ≤ (h+1)*(h+2) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 2*(h+1)^3 := quad
        _ ≤ 2*(64*2^h) := Nat.mul_le_mul_left 2 (cube_cost h)
        _ ≤ 128*(1+F) := by omega
    have h2 := Nat.mul_le_mul_left A h1
    nlinarith [Nat.zero_le (A^2*F),Nat.zero_le (A^2),Nat.zero_le (A*F)]
  · by_cases little : l < 128*A+1
    · have h1 := Nat.mul_le_mul (by omega : 1+h ≤ 1+F) (by omega : 2+l ≤ 128*A+2)
      have h2 := Nat.mul_le_mul_left A h1
      nlinarith [Nat.zero_le (A*F)]
    · have q : 128*A*(l+1)^2 ≤ (l+1)^3 := by
        calc
          _ ≤ (l+1)*(l+1)^2 := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have h1 : 64*(A*(1+h)*(2+l)) ≤ 128*A*(l+1)^2 := by
        have b := Nat.mul_le_mul_left (64*A*(l+1)) (by omega : 2+l ≤ 2*(l+1))
        have a := Nat.mul_le_mul_right (2+l) (Nat.mul_le_mul_left (64*A) (by omega : 1+h ≤ l+1))
        nlinarith
      have cubic := cube_cost l
      have enough : A*(1+h)*(2+l) ≤ 1+d := by omega
      have h2 : 1 ≤ (A*(128*A+256)+1)*(1+F) := Nat.mul_pos (by omega) (by omega)
      omega

/-- A repeatedly halved positive number of surviving gaps forces an
exponentially large initial population. -/
theorem multi_rounds {d n : Nat} (s : Nat → Nat) (initial : s 0 ≤ d)
    (halving : ∀ i, i+1<n → 2*(s (i+1)-1) ≤ s i-1)
    (multi : ∀ i, i<n → 2 ≤ s i) : n ≤ 1+d.log2 := by
  by_cases empty : n=0
  · omega
  have inv : ∀ i, i<n → 2^i*(s i-1) ≤ d-1 := by
    intro i
    induction i with
    | zero => intro; simp; omega
    | succ i ih =>
      intro valid
      have a := ih (by omega)
      have b := Nat.mul_le_mul_left (2^i) (halving i valid)
      rw [pow_succ]
      nlinarith
  have last := inv (n-1) (by omega)
  have positive := multi (n-1) (by omega)
  have t : 2^(n-1) ≤ d := by
    calc
      _ = 2^(n-1)*1 := by simp
      _ ≤ 2^(n-1)*(s (n-1)-1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d := last.trans (Nat.sub_le _ _)
  have nz : d ≠ 0 := by have := multi 0 (by omega); omega
  have lower := (Nat.le_log2 nz).2 t
  omega

end DequeSplay.CohortBudget
