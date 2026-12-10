module
public import SplayLaminar.Clock
import all Solution.Ackermann
import Mathlib.Tactic

/-! The diagonal of the clipped-logarithm hierarchy improves every fixed
row in the stated (uniform over n) little-o sense. -/
@[expose] public section
namespace SplayLaminar
open Finset Solution.Ackermann
noncomputable section

theorem below_rank {j x : Nat} (early : j<rank x) : cutoff<row j x := by
  have floor := row_floor j x
  by_contra! bad
  have eq := Nat.le_antisymm bad floor
  have n : rank x≤j := Nat.find_min' (show ∃i,row i x=cutoff from ⟨_,diagonal_witness x⟩) eq
  omega

theorem rank_eventually (t : Nat) : ∃N,∀x, N≤x→t≤rank x := by
  let cap := (range t).sup (fun i=>threshold i cutoff)
  refine ⟨cap+1,?_⟩
  intro x hx
  by_contra! h
  have thresholdHigh := (row_galois (j:=rank x) (x:=x) (le_refl cutoff)).1 (rank_spec x).le
  have ceiling : threshold (rank x) cutoff≤cap := le_sup (f:=fun i=>threshold i cutoff) (mem_range.2 h)
  omega

theorem row_remaining (j x : Nat) (early : j≤rank x) : cutoff+(rank x-j)≤row j x := by
  have step : ∀d,∀a, a+d=rank x → cutoff+d≤row a x := by
    intro d
    induction d with
    | zero => intro a _;simpa using row_floor a x
    | succ d ih =>
      intro a h
      have low := ih (a+1) (by omega)
      have down := row_height_lt a x (below_rank (by omega))
      omega
  exact step (rank x-j) j (by omega)

theorem lower_if_next {j x t : Nat} (live : cutoff<row (j+1) x)
    (high : t+2≤row (j+1) x) : 2^t<row j x := by
  have u := row_succ_clog j x live
  exact (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).1 (by omega)

theorem strict_gain (h A K : Nat) : ∃N, ∀x,N≤x→K*A^(rank x)<row h x := by
  let L := K + A*(h+7)+5
  obtain ⟨N,slow⟩ := rank_eventually (2*L+h+12)
  refine ⟨N,?_⟩
  intro x hx
  let r := rank x
  let t := r-h-6
  have big : 2*L+h+12≤r := slow x hx
  have room : 2*L+6≤t := by dsimp [t];omega
  have tl : 1≤t := by omega
  have reg : r=t+h+6 := by dsimp [t];omega
  have f1 := below_rank (j:=h+1) (x:=x) (by change _<r;omega)
  have f2 := below_rank (j:=h+2) (x:=x) (by change _<r;omega)
  have lo := row_remaining (h+2) x (by change _≤r;omega)
  change cutoff+(r-(h+2))≤_ at lo
  have first := lower_if_next (j:=h+1) (t:=t) f2 (by change t+2≤row (h+2) x;change 64+_≤_ at lo;omega)
  have prod := mul_lt_two_pow_of_ge L t room
  have bound : K+A*r+2≤2^t := by
    have scale := Nat.mul_le_mul_left (K+A*(h+6)+4) tl
    dsimp [L] at prod
    rw [reg]
    nlinarith
  have second := lower_if_next (j:=h) (t:=K+A*r) f1 (by omega)
  have scaled := Nat.mul_le_mul (Nat.lt_two_pow_self (n:=K)).le
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=A)).le r)
  rw [←pow_mul,←pow_add] at scaled
  exact scaled.trans_lt second

#print axioms strict_gain
end
end SplayLaminar
