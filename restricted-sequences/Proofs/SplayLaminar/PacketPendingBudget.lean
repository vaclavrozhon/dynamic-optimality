import SplayLaminar.PacketMoments

/-! Integer ledger for one contracting packet. Count an exceptional row
once even when it contains several true unmatched names. A billed row
with more names than the cutoff pays from actual root visits. -/
namespace SplayLaminar.Packet
open Finset

def shrinkCredit (cut m : Nat) : Nat := min 3 m + ((min cut m)^3).log2

private theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases zero : a=0
  · simp [zero]
  · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le zero).trans h)

private theorem credit_mono (cut : Nat) : Monotone (shrinkCredit cut) := by
  intro a b order
  apply Nat.add_le_add (min_le_min_left _ order)
  exact log_mono (Nat.pow_le_pow_left (min_le_min_left _ order) _)

private theorem credit_cap (cut m : Nat) :
    shrinkCredit cut m ≤ 3+3*(cut.log2+1) := by
  have hn := Nat.lt_log2_self (n:=cut)
  have power : (min cut m)^3 < 2^(3*(cut.log2+1)) := by
    rw [Nat.mul_comm 3, pow_mul]
    exact Nat.pow_lt_pow_left (lt_of_le_of_lt (min_le_left ..) hn) (by decide)
  by_cases zero : min cut m=0
  · simp [shrinkCredit,zero]
  · have small := (Nat.log2_lt (pow_ne_zero 3 zero)).2 power
    unfold shrinkCredit
    have := min_le_left 3 m
    omega

private theorem gain {cut m m' : Nat} (cap : m ≤ cut) (thin : m ≤ 3 → m' < m)
    (quarter : 4 ≤ m → 4*m' ≤ 3*m) (order_ : m' ≤ m) :
    1+shrinkCredit cut m' ≤ shrinkCredit cut m := by
  have cap' := order_.trans cap
  unfold shrinkCredit
  rw [min_eq_right cap, min_eq_right cap']
  by_cases low : m ≤ 3
  · have lower := thin low
    rw [min_eq_right low, min_eq_right (order_.trans low)]
    have monot := log_mono (Nat.pow_le_pow_left order_ 3)
    omega
  have ge : 4 ≤ m := by omega
  rcases Nat.eq_zero_or_pos m' with rfl | above
  · simp
    omega
  have q := Nat.pow_le_pow_left (quarter ge) 3
  have double : 2*m'^3 ≤ m^3 := by
    simp only [Nat.mul_pow] at q
    norm_num at q
    omega
  have dyad := log_mono double
  rw [Nat.log2_two_mul (by positivity)] at dyad
  have : min 3 m' ≤ min 3 m := min_le_min_left 3 order_
  omega

/-- A succession of genuine billed packet dates. Geometry pays for
exceptions and provides monotonicity, strict last-three removal, and
quarter thinning when the intermediate span has no true singleton. -/
theorem billed_span_budget {n : Nat} (cut : Nat) (population : Fin (n+1) → Nat)
    (exception : Fin n → Nat)
    (down : ∀i : Fin n, population i.succ ≤ population i.castSucc)
    (tail : ∀i : Fin n, exception i=0 → population i.castSucc ≤ cut →
      population i.castSucc ≤ 3 → population i.succ < population i.castSucc)
    (thin : ∀i : Fin n, exception i=0 → population i.castSucc ≤ cut →
      4 ≤ population i.castSucc → 4*population i.succ ≤ 3*population i.castSucc) :
    (cut+1)*n ≤ (cut+1)*(3+3*(cut.log2+1)+∑i,exception i)+∑i : Fin n,population i.castSucc := by
  let reserve : Fin (n+1) → Nat := fun i => (cut+1)*shrinkCredit cut (population i)
  have step (i : Fin n) :
      (cut+1)+reserve i.succ ≤ reserve i.castSucc+((cut+1)*exception i+population i.castSucc) := by
    have lower : reserve i.succ ≤ reserve i.castSucc :=
      Nat.mul_le_mul_left _ (credit_mono cut (down i))
    by_cases zero : exception i=0
    · by_cases small : population i.castSucc ≤ cut
      · have pay := Nat.mul_le_mul_left (cut+1) (gain small (tail i zero small) (thin i zero small) (down i))
        simp only [Nat.mul_add,Nat.mul_one] at pay
        simp only [reserve] at *
        omega
      · omega
    · have pay := Nat.mul_le_mul_left (cut+1) (show 1 ≤ exception i by omega)
      simp only [Nat.mul_one] at pay
      omega
  have all_ := Finset.sum_le_sum (s:=univ) (fun i _ => step i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,←mul_sum] at all_
  have tel := (Fin.sum_univ_castSucc reserve).symm.trans (Fin.sum_univ_succ reserve)
  have init := Nat.mul_le_mul_left (cut+1) (credit_cap cut (population 0))
  change reserve 0 ≤ _ at init
  rw [Nat.mul_add]
  rw [Nat.mul_comm n] at all_
  rw [Nat.add_mul, Nat.one_mul]
  omega

end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.billed_span_budget
