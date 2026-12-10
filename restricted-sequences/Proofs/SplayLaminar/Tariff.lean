module
public import SplayLaminar.Clock
import Mathlib.Tactic

/-! Uniform two-pass tariff with the physical volume charged at a prescribed
dyadic error. The three row estimates are kept as explicit hypotheses.
Their independent inputs are unchanged concurrent probes, old partners,
and actual visits inside routed pieces. -/
@[expose] public section
namespace SplayLaminar
noncomputable section

abbrev powFee (t : Nat) : ℚ := 2^t
abbrev err (t : Nat) : ℚ := (1/2)^t

theorem prec_mul (s e : Nat) : powFee s*err (e+s+2) = err e/4 := by
  simp only [powFee,err,pow_add]
  have inv : (2:ℚ)^s*(1/2:ℚ)^s=1 := by rw [←mul_pow]; norm_num
  calc
    _ = ((2:ℚ)^s*(1/2:ℚ)^s)*(1/2:ℚ)^e/4 := by ring
    _ = _ := by rw [inv,one_mul]

theorem fee_ge (e : Nat) : 1≤powFee e :=
  one_le_pow₀ (by norm_num : (1:ℚ)≤2)

structure Accounts where
  probes : Nat
  partners : Nat
  volume : Nat
  cost : Nat
  labels : Nat

def Tariff (s e : Nat) (scale : Nat) (I : Accounts) : Prop :=
  (I.cost:ℚ) ≤ powFee s*(I.probes+I.partners)+err e*I.volume+
               powFee s*(I.labels*scale)*(1+e+s)

def Fringe (b e : Nat) (q p v h out : Nat) : Prop :=
  (out:ℚ) ≤ powFee b*(q+p)+err e*v+powFee b*h*(1+e)

private theorem add_charges (c C q p v a t e Q Z J : ℚ)
    (cp : 1≤c) (Cp : 1≤C) (qp : 0≤q) (pp : 0≤p) (vp : 0≤v)
    (ap : 0≤a) (tp : 0≤t) (ep : 0≤e)
    (one : Q≤c*(q+p)+e*v/(4*c*C)+8*c*a*t)
    (two : Z≤C*(Q+p)+e*v/(4*c)+128*C*a*t)
    (three : J≤c*(Z+p)+e*v/4+2*c*a*t) :
    J ≤ (256*c^2*C)*(q+p)+e*v+(256*c^2*C)*a*t := by
  have cpos : 0<c := by linarith
  have Cpos : 0<C := by linarith
  have first := mul_le_mul_of_nonneg_left one (show 0≤c*C by positivity)
  have second := mul_le_mul_of_nonneg_left two cpos.le
  have cancel1 : c*C*(e*v/(4*c*C)) = e*v/4 := by field_simp
  have cancel2 : c*(e*v/(4*c)) = e*v/4 := by field_simp
  have main : J ≤ c^2*C*(q+p)+c*C*p+c*p+3*(e*v)/4+(8*c^2*C+128*c*C+2*c)*a*t := by
    rw [mul_add,mul_add,cancel1] at first
    rw [mul_add,mul_add,cancel2] at second
    linarith
  have le1 : c*C≤c^2*C := by nlinarith [mul_nonneg (sub_nonneg.mpr cp) (show 0≤c*C by positivity)]
  have le2 : c≤c^2*C := by nlinarith [mul_nonneg (sub_nonneg.mpr Cp) cpos.le]
  have row1 := mul_le_mul_of_nonneg_right le1 pp
  have row2 := mul_le_mul_of_nonneg_right le2 pp
  have row3 := mul_nonneg (show 0≤c^2*C by positivity) qp
  have row4 := mul_nonneg (show 0≤c^2*C by positivity) pp
  have price : 8*c^2*C+128*c*C+2*c≤256*c^2*C := by linarith
  have leaf := mul_le_mul_of_nonneg_right price (mul_nonneg ap tp)
  have time := mul_nonneg ep vp
  linarith

set_option maxHeartbeats 3500000 in
/-- Direct hull-to-piece pass, recursive piece-to-child pass, and final
child-to-physical-label pass. The stage count L must be at most 2f. -/
theorem two_pass (I : Accounts) (b s e f L q' Z : Nat) (levels : L≤2*f)
    (direct : Fringe b (e+(b+s)+2) I.probes I.partners I.volume (4*I.labels*L) q')
    (recurse : (Z:ℚ) ≤ powFee s*(q'+I.partners)+err (e+b+2)*I.volume+
      powFee s*(64*I.labels*L)*(1+(e+b+2)+s))
    (expand : Fringe b (e+2) Z I.partners I.volume (I.labels*L) I.cost) :
    Tariff (s+2*b+9) e f I := by
  let c := powFee b
  let C := powFee s
  let a : ℚ := I.labels*f
  let t : ℚ := 1+e+(s+2*b+9 : Nat)
  have cp : 1≤c := fee_ge _
  have Cp : 1≤C := fee_ge _
  have cpos : 0<c := by linarith
  have Cpos : 0<C := by linarith
  have gl : (I.labels:ℚ)*L≤2*a := by
    have l : (L:ℚ)≤2*(f:ℚ) := by exact_mod_cast levels
    have right := mul_le_mul_of_nonneg_left l (show 0≤(I.labels:ℚ) by positivity)
    dsimp [a]
    linarith
  have leD : (1+(e+(b+s)+2 : Nat):ℚ) ≤ t := by
    dsimp [t]; push_cast; linarith
  have leR : (1+(e+b+2 : Nat)+(s:ℚ)) ≤ t := by
    dsimp [t];push_cast;linarith
  have leE : (1+(e+2 : Nat):ℚ) ≤ t := by dsimp [t];push_cast;linarith
  have scaleD := mul_le_mul_of_nonneg_left (mul_le_mul gl leD (by positivity) (by positivity)) cpos.le
  have scaleR := mul_le_mul_of_nonneg_left (mul_le_mul gl leR (by positivity) (by positivity)) Cpos.le
  have scaleE := mul_le_mul_of_nonneg_left (mul_le_mul gl leE (by positivity) (by positivity)) cpos.le
  have herrD : err (e+(b+s)+2)*(I.volume:ℚ) = err e*I.volume/(4*c*C) := by
    have h := prec_mul (b+s) e
    rw [show powFee (b+s)=c*C from pow_add _ _ _] at h
    apply (eq_div_iff (by positivity : (4*c*C:ℚ)≠0)).2
    linear_combination 4*(I.volume:ℚ)*h
  have herrR : err (e+b+2)*(I.volume:ℚ) = err e*I.volume/(4*c) := by
    have h := prec_mul b e
    apply (eq_div_iff (by positivity : (4*c:ℚ)≠0)).2
    change c * err (e+b+2)=_ at h
    linear_combination 4*(I.volume:ℚ)*h
  have herrE : err (e+2)*(I.volume:ℚ) = err e*I.volume/4 := by
    simp only [err,pow_add];ring
  unfold Fringe at direct expand
  push_cast at direct recurse expand leD leR leE scaleD scaleR scaleE
  rw [←show c=powFee b from rfl] at direct expand
  rw [←show C=powFee s from rfl] at recurse
  rw [herrD] at direct
  rw [herrR] at recurse
  rw [herrE] at expand
  have res := add_charges c C I.probes I.partners I.volume a t (err e) q' Z I.cost cp Cp
    (by positivity) (by positivity) (by positivity) (by positivity) (by dsimp [t]; positivity)
    (by positivity) (by linarith) (by linarith) (by linarith)
  have pri : 256*c^2*C ≤ powFee (s+2*b+9) := by
    have growth : powFee (s+2*b+9)=512*c^2*C := by
      dsimp [c,C,powFee]
      rw [pow_add,pow_add,Nat.mul_comm 2 b,pow_mul]
      ring
    rw [growth]
    nlinarith [show 0≤c^2*C by positivity]
  have row := mul_le_mul_of_nonneg_right pri (show 0≤(I.probes:ℚ)+I.partners by positivity)
  have area := mul_le_mul_of_nonneg_right pri (show 0≤a*t by dsimp [a,t];positivity)
  change (I.cost:ℚ) ≤ powFee (s+2*b+9)*((I.probes:ℚ)+I.partners)+err e*I.volume+
    powFee (s+2*b+9)*a*t
  linarith

#print axioms two_pass
end
end SplayLaminar
