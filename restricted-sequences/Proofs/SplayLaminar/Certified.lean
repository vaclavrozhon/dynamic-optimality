module
public import SplayLaminar.Layers
public import SplayLaminar.Absorption
public import SplayLaminar.StrictGain
public import SplayLaminar.Census
import all Solution.Ackermann
import Mathlib.Tactic

/-! Diagonal pricing for retained actual visits, conditional on the
explicit local span bundle, the physical expansion, and, for the full
sequence, the bound on historical partners. -/
@[expose] public section
namespace SplayLaminar
open SplayTree Solution.Ackermann
noncomputable section

theorem retained (eligible : Accounts→Prop) (I : Accounts) (b : Nat)
    (system : HasBundles eligible b) (member : eligible I)
    (a n h p d T : Nat)
    (labels : I.labels≤2*d+1) (queries : I.probes≤h) (old : I.partners≤p)
    (volume : I.volume≤T) (expand : T≤2^a*(n+h+p+I.cost)) :
    ∀j, T ≤ 2^(a+1)*n+2^(2*(a+BaseExponent b j+4))*(h+p+(d+1)*row j (2*d+1)) :=
  fun j=>retained_from_tariff I a (BaseExponent b j) j _ _ _ _ _
    (layered eligible b system j I member (a+1)) labels queries old volume expand

theorem named (eligible : Accounts→Prop) (I : Accounts) (b : Nat)
    (system : HasBundles eligible b) (member : eligible I)
    (a c n h p d T : Nat) (positive : 1≤n) (hn : h≤n) (pn : p≤2^c*n) (dn : d≤n)
    (labels : I.labels≤2*d+1) (queries : I.probes≤h) (old : I.partners≤p)
    (volume : I.volume≤T) (expand : T≤2^a*(n+h+p+I.cost)) :
    T≤2^((2*a+4*b+c+40)*alpha0 (2*d+1))*n := by
  let x := 2*d+1
  let j := rank x
  let s := BaseExponent b j
  let E := 2*(a+s+4)
  let u := alpha0 x
  have one : 1≤u := (invAck_spec x).1
  have lvl : j+1≤u := by
    have fact := rank_le_alpha0 x
    change j≤u-1 at fact
    omega
  have input := retained eligible I b system member a n h p d T labels queries old volume expand j
  change T≤2^(a+1)*n+2^E*(h+p+(d+1)*row (rank x) x) at input
  rw [rank_spec] at input
  have sp : s≤1+u*(2*b+9) := Nat.add_le_add_left (Nat.mul_le_mul_right _ lvl) 1
  have bound : h+p+(d+1)*cutoff≤(129+2^c)*n := by
    change h+p+(d+1)*64≤(129+2^c)*n
    nlinarith
  have ge : a+1≤E := by dsimp [E];omega
  have hi := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 1≤2) ge)
  have q := Nat.mul_le_mul_left (2^E) bound
  have coeff : 2^E+2^E*(129+2^c)≤2^(E+c+9) := by
    have pos := Nat.one_le_two_pow (n:=c)
    rw [pow_add,pow_add]
    change _ ≤ (2^E*2^c)*512
    nlinarith [Nat.mul_le_mul_left (2^E) pos]
  have phase : T≤2^(E+c+9)*n := by
    calc
      _ ≤ 2^E*n+2^E*((129+2^c)*n) := input.trans (Nat.add_le_add hi q)
      _ = (2^E+2^E*(129+2^c))*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n coeff
  have ex : E+c+9≤(2*a+4*b+c+40)*u := by
    have spare := Nat.mul_le_mul_left (2*a+c+19) one
    dsimp [E]
    nlinarith
  exact phase.trans (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) ex))

#print axioms retained
#print axioms named
end
end SplayLaminar
