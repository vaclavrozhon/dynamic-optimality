module
public import Mathlib

/-! Quantitative large-lag rejection. The tuning parameter is an integer b;
using κ=b² replaces division by sqrt κ by an equivalent multiplication by b.
Distinct eligible slack labels are supplied by physical observations. -/
@[expose] public section
namespace SplayAllAge

def lagCut (b g : ℕ) := (b*(g+1))^2

/-- An individual old or new owner/child pairing whose slack g is injective
over its failed levels pays at most sqrt(ell)/b such levels. -/
theorem distinct_lag_levels {I : Type*} (Z : Finset I) (gap : I → ℕ) (b ell : ℕ)
    (bp : 1≤b) (inject : Set.InjOn gap (↑Z : Set I))
    (fail : ∀ z ∈ Z, lagCut b (gap z) ≤ ell) : b*Z.card ≤ Nat.sqrt ell := by
  classical
  let bound := Nat.sqrt ell / b
  have fit : ∀ z ∈ Z, gap z ∈ Finset.range bound := by
    intro z hz
    have a := Nat.le_sqrt'.mpr (fail z hz)
    change b*(gap z+1)≤Nat.sqrt ell at a
    have lim : gap z+1 ≤ bound := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using a)
    exact Finset.mem_range.mpr (by omega)
  have card := Finset.card_le_card_of_injOn gap fit inject
  rw [Finset.card_range] at card
  exact (Nat.mul_le_mul_left b card).trans (Nat.mul_div_le _ _)

theorem dyadic_height_budget (f : ℕ) : 2^(Nat.log2 (1+f)) ≤ 1+f := by
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 (by omega)

/-- The number of active rounds with at least two residents in an old
lag-suffix times the maximum level multiplicity is O(ell). -/
theorem log_sqrt_fee (ell : ℕ) :
    (1+Nat.log2 (1+ell))*Nat.sqrt ell ≤ 4*ell := by
  by_cases zero : ell = 0
  · simp [zero]
  let t := Nat.log2 (1+ell)
  have exp : 2^t ≤ 1+ell := dyadic_height_budget ell
  have twice : 1+t≤2*(t/2+1) := by omega
  have front : 1+t≤2*2^(t/2) := twice.trans (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self)
  have half : (2^(t/2))*(2^(t/2)) ≤ 2^t := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sqrtRange := Nat.lt_succ_sqrt ell
  change ell<(Nat.sqrt ell+1)*(Nat.sqrt ell+1) at sqrtRange
  have lim : (2^(t/2))*(2^(t/2)) ≤ (Nat.sqrt ell+1)*(Nat.sqrt ell+1) :=
    half.trans (exp.trans (by omega))
  have root := Nat.mul_self_le_mul_self_iff.mp lim
  have positive : 1 ≤ Nat.sqrt ell := Nat.le_sqrt.mpr (by omega)
  have slope : 1+t ≤ 4*Nat.sqrt ell := by omega
  have charge := Nat.mul_le_mul_right (Nat.sqrt ell) slope
  have square := Nat.sqrt_le ell
  change (1+t)*Nat.sqrt ell≤4*ell
  nlinarith only [charge,square]

/-- Several old distinct predecessor observations for the same capture. The
subrun bound is ungated: all thresholds share the same old set of names. -/
theorem old_lag_bundle {I E : Type*} (preds : Finset I) (levels : I → Finset E)
    (gap : I → E → ℕ) (b ell C : ℕ) (bp : 1≤b)
    (rounds : preds.card ≤ C*(1+Nat.log2 (1+ell)))
    (inject : ∀ c ∈ preds, Set.InjOn (gap c) (↑(levels c) : Set E))
    (failed : ∀ c ∈ preds, ∀ j ∈ levels c, lagCut b (gap c j) ≤ ell) :
    b*(∑ c ∈ preds,(levels c).card) ≤ (4*C)*ell := by
  have invoice : ∀ c∈preds, b*(levels c).card ≤ Nat.sqrt ell :=
    fun c hc => distinct_lag_levels (levels c) (gap c) b ell bp (inject c hc) (failed c hc)
  have mass := Finset.sum_le_sum invoice
  rw [← Finset.mul_sum] at mass
  simp only [Finset.sum_const,nsmul_eq_mul] at mass
  obtain bounds := Nat.mul_le_mul_right (Nat.sqrt ell) rounds
  have fee := Nat.mul_le_mul_left C (log_sqrt_fee ell)
  nlinarith only [mass,bounds,fee]

/-- A single old capture contributes at most once per selected level in
each of the two remaining failure types. -/
theorem single_lag_bundle {I : Type*} (levels : Finset I) (gap : I → ℕ) (b ell : ℕ)
    (bp : 1≤b) (inject : Set.InjOn gap (↑levels : Set I))
    (failed : ∀ j ∈ levels, lagCut b (gap j) ≤ ell) :
    b*levels.card ≤ ell :=
  (distinct_lag_levels levels gap b ell bp inject failed).trans (Nat.sqrt_le_self ell)

theorem sum_lag_fees {A : Type*} (edges : Finset A) (bill lag : A → ℕ) (b C : ℕ)
    (each : ∀ a∈edges, b*bill a ≤ C*lag a) :
    b*(∑ a∈edges,bill a) ≤ C*(∑ a∈edges,lag a) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum each

end SplayAllAge
