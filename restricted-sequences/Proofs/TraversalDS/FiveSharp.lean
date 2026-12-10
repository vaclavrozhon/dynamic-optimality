module
public import TraversalDS.Four
import all Solution.Ackermann

/-! Inverse-Ackermann order-four Davenport–Schinzel rate with the exact
base two from the fixed MWYZ inverse. The quotient pays two per middle
name. The linear four-formation alphabet cost is absorbed in the
additive term of an inhomogeneous doubling recurrence. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset SplayTree Solution.Ackermann
noncomputable section

def fiveCoeff : Nat → Nat
  | 0 => 80
  | k+1 => 2*fiveCoeff k+40+8*k

theorem five_coeff_exact (k : Nat) : fiveCoeff k+8*k+48=128*2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [fiveCoeff,Nat.pow_succ];omega

def StageFive (k j : Nat) := ∀{β : Type} [LinearOrder β] (M : Matrix β),
  M.cols.card≤(ackermann (k+1) j)^2 → M.Safe 5 → M.Tariff (fiveCoeff k) (96*(k+j+1)^2)

private theorem five_base (j : Nat) (jp : 1≤j) : StageFive 0 j := by
  intro β ord M size safe
  have bw : M.cols.card≤2^(2*j) := by
    change M.cols.card≤(2^j)^2 at size
    simpa [←pow_mul,Nat.mul_comm] using size
  exact tariff_mono ((binary (2*j) M bw).2 safe) (by decide) (by
    simp only [Nat.zero_add];nlinarith)

private theorem five_reset (k : Nat) (old : StageFive k 2) : StageFive (k+1) 1 := by
  intro β ord M size safe
  rw [ack_step_col1 (i:=k+1) (by omega)] at size
  exact tariff_mono (old M size safe) (by rw [fiveCoeff];omega) (by rw [show k+1+1+1=k+2+1 by omega])

private theorem macro_min (k j : Nat) (jp : 1≤j) : 4*(k+1)≤ackermann (k+2) j := by
  apply Nat.le_trans _ ((ack_strictMono_j _).monotone jp)
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega]
    have := ack_col1_double (k+2) (by omega)
    omega

private theorem five_columns (k j m : Nat) (jp : 1≤j) :
    (96*(k+1+j+1)^2+2*(12*(k+1+j))+1)*m+2*(300*m)≤96*(k+1+(j+1)+1)^2*m := by
  rw [show 2*(300*m)=600*m by ring,←Nat.add_mul]
  apply Nat.mul_le_mul_right
  nlinarith

private theorem five_step (k j : Nat) (jp : 1≤j) (inner : StageFive (k+1) j)
    (outer : ∀t,1≤t→StageFive k t) : StageFive (k+1) (j+1) := by
  intro β ord M size safe
  let w := ackermann (k+2) j
  have big : 4*(k+1)≤w := macro_min k j jp
  have ws : 0<w^2 := Nat.pow_pos (by omega)
  by_cases narrow : M.cols.card≤w^2
  · exact tariff_mono (inner M narrow safe) le_rfl
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  let Q := M.uniform (w^2)
  have small (i : Nat) : (Q.band i).card≤w^2 := M.uniform_cols ws i
  have step : ackermann (k+2) (j+1) = ackermann (k+1) w := ack_step_succ (by omega) jp
  rw [step] at size
  have width := (M.uniform_labels (w^2)).trans size
  have price := outer w (by omega) Q.coarse width (Q.safe_coarse safe)
  change Q.coarse.mass≤fiveCoeff k*Q.globalNames.card+96*(k+w+1)^2*Q.labels.card at price
  have av := M.uniform_area ws
  change Q.labels.card*w^2≤M.cols.card+w^2 at av
  have area : Q.labels.card*w^2≤2*M.cols.card := by omega
  have sq := Nat.pow_le_pow_left (show 4*(k+w+1)≤5*w by omega) 2
  have coeff : 96*(k+w+1)^2≤150*w^2 := by nlinarith
  have fee : 96*(k+w+1)^2*Q.labels.card≤300*M.cols.card := calc
    _ ≤ (150*w^2)*Q.labels.card := Nat.mul_le_mul_right _ coeff
    _ = 150*(Q.labels.card*w^2) := by ring
    _ ≤ 150*(2*M.cols.card) := Nat.mul_le_mul_left _ area
    _ = _ := by ring
  exact Q.five safe (fiveCoeff (k+1)) (96*(k+1+j+1)^2) (16+4*(k+1)) (12*(k+1+j))
    (fiveCoeff k) (300*M.cols.card) (96*(k+1+(j+1)+1)^2*M.cols.card)
    (fun i _ => inner _ (small i) (Q.safe_local safe i))
    (fun i _ => four_stages (k+1) j jp _ (small i) (Q.safe_start safe (by decide) i))
    (fun i _ => four_stages (k+1) j jp _ (small i) (Q.safe_end safe (by decide) i))
    (price.trans (Nat.add_le_add_left fee _)) (by rw [fiveCoeff];omega)
    (five_columns k j M.cols.card jp)

theorem five_stages (k : Nat) : ∀j,1≤j→StageFive k j := by
  induction k with
  | zero => exact five_base
  | succ k ih =>
    intro j jp
    cases j with
    | zero => omega
    | succ j =>
      induction j with
      | zero => exact five_reset k (ih 2 (by decide))
      | succ j mid => exact five_step k (j+1) (by omega) (mid (by omega)) ih

private theorem square_le_exp (s : Nat) : (s+1)^2≤4*2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rcases s with _|_|s
    · decide
    · decide
    · have twice : 4*2^(s+1+1+1) = 2*(4*2^(s+1+1)) := by rw [pow_succ (2:Nat) (s+1+1)];ring
      rw [twice]
      calc _ ≤ 2*((s+1+1+1)^2) := by ring_nf;omega
           _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem five_diagonal {β : Type} [LinearOrder β] (M : Matrix β) (u : Nat) (m : M.cols.card≤u) (safe : M.Safe 5) :
    M.Tariff (128*2^alpha0 u) (384*2^alpha0 u) := by
  let s := alpha0 u
  have sp : 1≤s := (invAck_spec u).1
  have eq : s-1+1=s := by omega
  have ap : 1≤ackermann s 1 := by have := ack_ge_two_mul s 1 (by decide);omega
  have wide : M.cols.card≤(ackermann (s-1+1) 1)^2 := by
    rw [eq]
    exact (m.trans (invAck_spec u).2.1).trans (by simpa only [pow_one] using Nat.pow_le_pow_right ap (by decide : 1≤2))
  have st := five_stages (s-1) 1 (by decide) M wide safe
  apply tariff_mono st
  · have coeff := five_coeff_exact (s-1)
    have grow := Nat.pow_le_pow_right (by decide : 1≤2) (Nat.sub_le s 1)
    change fiveCoeff (s-1)≤128*2^s
    omega
  · change 96*(s-1+1+1)^2≤384*2^s
    rw [eq]
    calc _ ≤ 96*(4*2^s) := Nat.mul_le_mul_left _ (square_le_exp s)
         _ = _ := by ring

theorem sharp_rectangle {β : Type} [LinearOrder β] (M : Matrix β) (safe : M.Safe 5) :
    M.mass≤M.cols.card+4100*2^alpha0 (4*M.names.card+1)*M.names.card := by
  let Q := M.tipGroups
  let a := 2^alpha0 (4*M.names.card+1)
  by_cases empty : M.names.card=0
  · have h:=M.trivial_area;rw [empty,Nat.zero_mul] at h;omega
  have small : Q.labels.card≤5*M.names.card := M.tip_groups_count.trans (by omega)
  have high := Q.coarse.five_diagonal _ M.tip_groups_count (Q.safe_coarse safe)
  change Q.coarse.mass≤(128*a)*Q.globalNames.card+(384*a)*Q.labels.card at high
  have n := Nat.mul_le_mul_left (128*a) (Finset.card_le_card Q.global_sub)
  have cols := Nat.mul_le_mul_left (384*a) small
  have cap : Q.coarse.mass≤0*Q.globalNames.card+(2048*a)*M.names.card := calc
    _ ≤ (128*a)*M.names.card+(384*a)*(5*M.names.card) := high.trans (Nat.add_le_add n cols)
    _ = _ := by ring
  have total := Q.five safe 2 0 1 0 0 ((2048*a)*M.names.card) (M.cols.card+2*((2048*a)*M.names.card))
    (fun i _=>tariff_mono (M:=Q.on (Q.locals i) i) (tip_local M i) (by decide) le_rfl)
    (fun i _=>tip_first M i) (fun i _=>tip_last M i) cap (by decide) (by simp)
  have highCoeff : 2+4096*a≤4100*a := by have : 1≤a := Nat.one_le_two_pow;omega
  change _≤M.cols.card+4100*a*M.names.card
  calc _ ≤ _ := total
       _ = M.cols.card+(2+4096*a)*M.names.card := by ring
       _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ highCoeff) _

#print axioms sharp_rectangle
end
end TraversalDS.Matrix
