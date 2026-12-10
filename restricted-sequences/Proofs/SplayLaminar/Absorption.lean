module
public import SplayLaminar.Tariff
import Mathlib.Tactic

/-! Conversion of a finite hull tariff to a price for actual visits.
The physical hypotheses remain visible: active labels come from retained
forks, old partners have a separate budget, and the actual expansion
bounds visits by raw population plus occupied-label cells. -/
@[expose] public section
namespace SplayLaminar
noncomputable section

theorem absorb {T mass cells : ℚ} {a : Nat} (expands : T≤powFee a*(mass+cells))
    {term : ℚ} (price : cells≤term+err (a+1)*T) :
    T≤2*powFee a*(mass+term) := by
  have scale := mul_le_mul_of_nonneg_left price (show 0≤powFee a by positivity)
  have exactPrice : powFee a*(err (a+1)*T)=T/2 := by
    dsimp [powFee,err]
    rw [pow_succ,mul_div_assoc',←mul_assoc]
    have inv : (2:ℚ)^a*(1/2:ℚ)^a=1 := by rw [←mul_pow];norm_num
    linear_combination (T/2)*inv
  rw [mul_add,exactPrice] at scale
  linarith

theorem retained_from_tariff (I : Accounts) (a s j n h p d T : Nat)
    (price : Tariff s (a+1) (row j I.labels) I)
    (labels : I.labels≤2*d+1) (queries : I.probes≤h) (old : I.partners≤p)
    (volume : I.volume≤T) (expands : T≤2^a*(n+h+p+I.cost)) :
    T ≤ 2^(a+1)*n + 2^(2*(a+s+4))*(h+p+(d+1)*row j (2*d+1)) := by
  let f := row j (2*d+1)
  let c := powFee a
  let C := powFee s
  let A : ℚ := (d+1)*f
  let t : ℚ := 1+(a+1 : Nat)+s
  have c1 := fee_ge a
  have C1 := fee_ge s
  change 1≤c at c1
  change 1≤C at C1
  have cpos : 0≤c := by linarith
  have Cpos : 0≤C := by linarith
  have q1 : (I.probes:ℚ)≤h := by exact_mod_cast queries
  have p1 : (I.partners:ℚ)≤p := by exact_mod_cast old
  have vv : (I.volume:ℚ)≤T := by exact_mod_cast volume
  have s1 : I.labels*row j I.labels≤2*((d+1)*f) := by
    have q : I.labels≤2*(d+1) := by omega
    exact (Nat.mul_le_mul q (row_mono j labels)).trans_eq (Nat.mul_assoc _ _ _)
  have area : (I.labels:ℚ)*row j I.labels ≤ 2*A := by
    dsimp [A];exact_mod_cast s1
  have clock := mul_le_mul_of_nonneg_left (add_le_add q1 p1) Cpos
  have val := mul_le_mul_of_nonneg_left vv (show 0≤err (a+1) by positivity)
  have tile := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left area Cpos) (show 0≤t by dsimp [t];positivity)
  have bound : (I.cost:ℚ) ≤ (C*((h:ℚ)+p)+2*C*A*t)+err (a+1)*T := by
    change _ ≤ C*(_+_)+err (a+1)*_+C*((I.labels:ℚ)*row j I.labels)*t at price
    linarith
  have trueBound : (T:ℚ)≤c*((n:ℚ)+h+p+I.cost) := by dsimp [c,powFee];exact_mod_cast expands
  have raw := absorb (a:=a) trueBound bound
  have lim : t ≤ 2^(a+s+3) := by
    have big := Nat.lt_two_pow_self (n:=a+s+3)
    have small : 1+(a+1)+s≤2^(a+s+3) := by omega
    dsimp [t];exact_mod_cast small
  have upper : c*C*t ≤ powFee (a+s+(a+s+3)) := by
    have m := mul_le_mul_of_nonneg_left lim (show 0≤c*C by positivity)
    simpa only [c,C,powFee,pow_add,Nat.cast_ofNat] using m
  have fee : 4*c*C*t ≤ powFee (2*(a+s+4)) := by
    have eq : 2*(a+s+4)=(a+s+(a+s+3))+5 := by omega
    rw [eq,show powFee (a+s+(a+s+3)+5)=powFee (a+s+(a+s+3))*32 by
      dsimp [powFee];rw [pow_add];norm_num]
    nlinarith [show 0≤powFee (a+s+(a+s+3)) by positivity]
  have one : 1≤t := by dsimp [t];push_cast; linarith [show 0≤(a:ℚ) by positivity,show 0≤(s:ℚ) by positivity]
  have cC := le_mul_of_one_le_right cpos C1
  have cCt := le_mul_of_one_le_right (show 0≤c*C by positivity) one
  have line : 2*c*(1+C)≤powFee (2*(a+s+4)) := by nlinarith
  have rows := mul_le_mul_of_nonneg_right line (show 0≤(h:ℚ)+p by positivity)
  have ar := mul_le_mul_of_nonneg_right fee (show 0≤A by dsimp [A];positivity)
  have final : (T:ℚ)≤powFee (a+1)*n+powFee (2*(a+s+4))*((h:ℚ)+p+A) := by
    rw [show powFee (a+1)=c*2 from pow_succ _ _]
    change (T:ℚ)≤2*c*((n:ℚ)+h+p+(C*((h:ℚ)+p)+2*C*A*t)) at raw
    linarith
  dsimp [A,c,C,powFee] at final
  exact_mod_cast final

#print axioms retained_from_tariff
end
end SplayLaminar
