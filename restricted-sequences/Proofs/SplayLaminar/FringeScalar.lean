module
public import SplayLaminar.Tariff
import Mathlib.Tactic

@[expose] public section
namespace SplayLaminar

/-- Removing the integer precision scale in the physical fringe invoice. -/
theorem fringe_from_scaled {e q p v h J : Nat}
    (bill : 2^(e+2)*J ≤ 2^(e+2)*(15*q+2*p)+4*v+
      4*2^(e+2)*h*(1+Nat.clog 2 (2^(e+2)))) :
    Fringe 5 e q p v h (J+h) := by
  rw [Nat.clog_pow 2 (e+2) (by decide)] at bill
  let k : ℚ := 2^(e+2)
  have hk : 0<k := by dsimp [k]; positivity
  have scale : k*err e=4 := by
    dsimp [k,err]
    rw [pow_add]
    have inv : (2:ℚ)^e*(1/2:ℚ)^e=1 := by rw [←mul_pow]; norm_num
    calc
      _ = ((2:ℚ)^e*(1/2:ℚ)^e)*4 := by ring
      _ = 4 := by rw [inv,one_mul]
  have raw : k*(J:ℚ) ≤ k*(15*q+2*p)+4*v+4*k*h*(1+(e+2)) := by
    dsimp [k]
    exact_mod_cast bill
  have normalized : (J:ℚ) ≤ 15*q+2*p+err e*v+4*h*(1+(e+2)) := by
    by_contra! bad
    have opp := mul_lt_mul_of_pos_left bad hk
    have reduce : k*(15*q+2*p+err e*v+4*h*(1+(e+2))) =
        k*(15*q+2*p)+4*v+4*k*h*(1+(e+2)) := by
      calc
        _ = k*(15*q+2*p)+(k*err e)*v+4*k*h*(1+(e+2)) := by ring
        _ = _ := by rw [scale]
    rw [reduce] at opp
    exact (not_lt_of_ge raw) opp
  unfold Fringe
  norm_num [powFee]

  nlinarith [show 0≤(h:ℚ)*e by positivity]

end SplayLaminar
