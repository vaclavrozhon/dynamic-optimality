module
public import Splay.AllAgeGroup
public import Splay.AllAgePacking
public import Splay.AllAgeLag

/-! Global finite billing for every successful high-to-low level incidence
and all three large-lag rejection classes in ordinary resident rounds. -/
@[expose] public section
namespace SplayAllAge

def gainHeight (F : V → ℕ) (v : V) := Nat.log2 (1+F v)

theorem polynomial_cut (b g degree : ℕ) :
    (lagCut b g+1)^degree ≤ (b^2+1)^degree*(g+1)^(2*degree) := by
  have growth : lagCut b g+1 ≤ (b^2+1)*(g+1)^2 := by
    unfold lagCut
    rw [Nat.mul_pow]
    nlinarith [Nat.zero_le (g*g)]
  calc
    _ ≤ ((b^2+1)*(g+1)^2)^degree := Nat.pow_le_pow_left growth _
    _ = _ := by rw [Nat.mul_pow,Nat.pow_mul]

/-- Geometric packing of k^degree per-cell bills. No constant depends on b
or on the maximal activity or lag in the instance. -/
theorem good_sum {V : Type*} (A : Finset V) (F : V → ℕ) (J G : Finset ℕ)
    (b C degree : ℕ) (good : ℕ → ℕ → ℕ)
    (per : ∀ j∈J, ∀ g∈G, good j g ≤ C*(lagCut b g+1)^degree*2^j*
      (A.filter (fun v => j+g ≤ gainHeight F v)).card) :
    (∑ j∈J,∑ g∈G,good j g) ≤
      ((C*(b^2+1)^degree)*(6*polyConst (2*degree)))*(A.card+∑ v∈A,F v) := by
  classical
  let D := C*(b^2+1)^degree
  let rows j g := (A.filter (fun v => j+g ≤ gainHeight F v)).card
  have comparison : ∀ j∈J, ∀ g∈G, good j g ≤
      D*((g+1)^(2*degree)*2^j*rows j g) := by
    intro j hj g hg
    have fac := Nat.mul_le_mul_left C (polynomial_cut b g degree)
    have fee := Nat.mul_le_mul_right (rows j g) (Nat.mul_le_mul_right (2^j) fac)
    exact (per j hj g hg).trans (by simpa [D,Nat.mul_assoc] using fee)
  have packed := height_packing A (gainHeight F) (2*degree) J G
  have keyBill : (∑ v∈A,2^gainHeight F v) ≤ A.card+∑ v∈A,F v := by
    have one := Finset.sum_le_sum (s := A) (fun v _ => dyadic_height_budget (F v))
    simpa [gainHeight,Finset.sum_add_distrib] using one
  calc
    _ ≤ ∑ j∈J,∑ g∈G,D*((g+1)^(2*degree)*2^j*rows j g) :=
      Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (comparison j hj))
    _ = D*(∑ j∈J,∑ g∈G,(g+1)^(2*degree)*2^j*rows j g) := by simp only [Finset.mul_sum]
    _ ≤ D*((6*polyConst (2*degree))*(∑ v∈A,2^gainHeight F v)) := Nat.mul_le_mul_left D packed
    _ ≤ D*((6*polyConst (2*degree))*(A.card+∑ v∈A,F v)) := Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ keyBill)
    _ = _ := by simp only [D,Nat.mul_assoc]

theorem good_group_sum {V X S N : Type*} [DecidableEq X] [DecidableEq S] [DecidableEq N]
    (A : Finset V) (F : V → ℕ) (J G : Finset ℕ) (b C : ℕ) (cp : 1≤C)
    (good : ℕ → ℕ → Finset X)
    (cert : ∀j∈J, ∀g∈G, AllAgeGroup (good j g) S N C (lagCut b g) (2^j)
      (A.filter (fun v=>j+g ≤ gainHeight F v)).card) :
    (∑ j∈J,∑ g∈G,(good j g).card) ≤
      (((10*C)*(b^2+1)^3)*(6*polyConst 6))*(A.card+∑ v∈A,F v) :=
  good_sum A F J G b (10*C) 3 _ (fun j hj g hg =>
    (cert j hj g hg).good_bound cp (Nat.one_le_pow _ _ (by decide)))

/-- Three finite failure populations. Here each old charge uses one
predecessor of the original lag-suffix, while the two new-edge charges
use one fixed former donor across all of their failed levels. -/
theorem three_lag_sums {E I L : Type*} (edges : Finset E) (lag : E → ℕ)
    (preds : E → Finset I) (old : E → I → Finset L) (oldGap : E → I → L → ℕ)
    (fresh final : E → Finset L) (freshGap finalGap : E → L → ℕ) (b C : ℕ) (bp : 1≤b)
    (rounds : ∀ e∈edges, (preds e).card ≤ C*(1+Nat.log2 (1+lag e)))
    (oldInj : ∀ e∈edges, ∀ c∈preds e, Set.InjOn (oldGap e c) (↑(old e c) : Set L))
    (oldFail : ∀ e∈edges, ∀ c∈preds e, ∀ j∈old e c, lagCut b (oldGap e c j) ≤ lag e)
    (freshInj : ∀ e∈edges,Set.InjOn (freshGap e) (↑(fresh e) : Set L))
    (freshFail : ∀ e∈edges, ∀ j∈fresh e, lagCut b (freshGap e j) ≤ lag e)
    (finalInj : ∀ e∈edges,Set.InjOn (finalGap e) (↑(final e) : Set L))
    (finalFail : ∀ e∈edges, ∀ j∈final e, lagCut b (finalGap e j) ≤ lag e) :
    b*(∑ e∈edges,((∑ c∈preds e,(old e c).card)+(fresh e).card+2*(final e).card))
      ≤ (4*C+3)*(∑ e∈edges,lag e) := by
  apply sum_lag_fees
  intro e he
  have prior := old_lag_bundle (preds e) (old e) (oldGap e) b (lag e) C bp
    (rounds e he) (oldInj e he) (oldFail e he)
  have later := single_lag_bundle (fresh e) (freshGap e) b (lag e) bp (freshInj e he) (freshFail e he)
  have last := single_lag_bundle (final e) (finalGap e) b (lag e) bp (finalInj e he) (finalFail e he)
  nlinarith only [prior,later,last]

/-- End result after the physical partition and first-lag-moment theorem
are substituted. In particular the total movement term has coefficient
independent of the tuning parameter b before division by b. -/
theorem all_age_variation {D Good Bad N T C C₀ A b : ℕ}
    (partition : D≤Good+Bad)
    (packed : Good ≤ C*(b^2+1)^3*N)
    (failed : b*Bad ≤ A*(T+N))
    (moment : A≤C₀) :
    b*D ≤ (b*C*(b^2+1)^3)*N + C₀*(T+N) := by
  have bound := Nat.mul_le_mul_left b partition
  have g := Nat.mul_le_mul_left b packed
  have a := Nat.mul_le_mul_right (T+N) moment
  nlinarith only [bound,g,failed,a]

end SplayAllAge
