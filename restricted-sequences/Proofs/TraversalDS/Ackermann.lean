module
public import TraversalDS.Binary
public import Challenge.MainDefinitions
import all Solution.Ackermann

/-! An elementary rectangular induction. A level-(k,j) matrix has at
most A_{k+1}(j)^4 columns. At the next column index, a band width of
A_{k+1}(j)^4 pays for all four powers in the lower-level quotient. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset SplayTree Solution.Ackermann
noncomputable section

def charging (k : Nat) := 64^(k+1)

def Stage (k j : Nat) := ∀{β : Type} [LinearOrder β] (M : Matrix β),
  M.cols.card≤(ackermann (k+1) j)^4 →
    (M.Safe 4 → M.Tariff (charging k) (charging k*j^2)) ∧
    (M.Safe 5 → M.Tariff (16*charging k) (16*charging k*j^4))

private theorem slab_fee {q w m d : Nat} (wp : 1≤w) (dp : d≤4) (area : q*w^4≤2*m) (a : Nat) :
    a*w^d*q≤(2*a)*m := by
  have cap := Nat.le_trans (Nat.mul_le_mul_left q (Nat.pow_le_pow_right wp dp)) area
  calc
    _ = a*(q*w^d) := by ring
    _ ≤ a*(2*m) := Nat.mul_le_mul_left a cap
    _ = _ := by ring

private theorem extra_four (p j m : Nat) (pp : 1≤p) :
    (64*p*j^2+3)*m+2*((2*p)*m)≤64*p*(j+1)^2*m := by
  have h : j^2+1≤(j+1)^2 := by nlinarith [Nat.zero_le j]
  have up := Nat.mul_le_mul_left (64*p) h
  have r : 3+4*p≤64*p := by omega
  calc
    _ = (64*p*j^2+(3+4*p))*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right m (by rw [Nat.mul_add,Nat.mul_one] at up;omega)

private theorem extra_five (p j m : Nat) (pp : 1≤p) :
    (16*(64*p)*j^4+2*(64*p*j^2)+1)*m + 2*((2*(16*p))*m)≤16*(64*p)*(j+1)^4*m := by
  have grow : j^4+(j^2+1)≤(j+1)^4 := by nlinarith [Nat.zero_le (j^3)]
  have hi := Nat.mul_le_mul_left (16*(64*p)) grow
  have coeff := Nat.mul_le_mul_right (j^2) (show 2*(64*p)≤16*(64*p) by omega)
  have unit : 1+4*(16*p)≤16*(64*p) := by omega
  calc
    _ = (16*(64*p)*j^4+(2*(64*p))*(j^2)+(1+4*(16*p)))*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right m (by
      simp only [Nat.mul_add,Nat.mul_one] at hi;omega)

private theorem first_stage (j : Nat) (jp : 1≤j) : Stage 0 j := by
  intro β ord M width
  have size : M.cols.card≤2^(4*j) := by
    change M.cols.card≤(2^j)^4 at width
    simpa [←Nat.pow_mul,Nat.mul_comm] using width
  obtain ⟨four,five⟩ := binary (4*j) M size
  have sq : j≤j^2 := by simpa [pow_two] using Nat.mul_le_mul_left j jp
  have fourth : j^2≤j^4 := Nat.pow_le_pow_right jp (by decide)
  constructor
  · intro h;apply tariff_mono (four h) (by decide)
    change 3*(4*j)≤64*j^2;omega
  · intro h;apply tariff_mono (five h) (by decide)
    change 4*(4*j)^2≤16*64*j^4
    calc _=64*j^2 := by ring
         _≤_ := Nat.mul_le_mul (by decide) fourth

private theorem reset_stage (k : Nat) (old : Stage k 2) : Stage (k+1) 1 := by
  intro β ord M size
  have width : M.cols.card≤(ackermann (k+1) 2)^4 := by
    rw [←ack_step_col1 (i:=k+1) (by omega)]
    exact size
  have ⟨old4,old5⟩ := old M width
  have bump : charging (k+1)=64*charging k := by simp [charging,pow_succ,Nat.mul_comm]
  rw [bump]
  constructor
  · intro h;apply tariff_mono (old4 h)
    · have le := Nat.mul_le_mul_right (charging k) (by decide : 1≤64)
      simpa using le
    · simp only [one_pow,Nat.mul_one];norm_num;omega
  · intro h;apply tariff_mono (old5 h)
    · omega
    · simp only [one_pow,Nat.mul_one];norm_num;omega

private theorem next_stage (k j : Nat) (jp : 1≤j) (inner : Stage (k+1) j)
    (outer : ∀t,1≤t→Stage k t) : Stage (k+1) (j+1) := by
  intro β ord M size
  let w := ackermann (k+1+1) j
  have wp : 1≤w := Nat.le_trans (by omega : 1≤2*j) (ack_ge_two_mul _ _ jp)
  have wp4 : 0<w^4 := Nat.pow_pos wp
  have val : ackermann (k+1+1) (j+1)=ackermann (k+1) w := ack_step_succ (by omega) jp
  by_cases narrow : M.cols.card≤w^4
  · obtain ⟨four,five⟩ := inner M narrow
    exact ⟨fun h=>tariff_mono (four h) le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ j) 2)),
      fun h=>tariff_mono (five h) le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ j) 4))⟩
  let Q := M.uniform (w^4)
  have small (i:Nat) : (Q.band i).card≤w^4 := M.uniform_cols wp4 i
  have macroWidth : Q.coarse.cols.card≤(ackermann (k+1) w)^4 := by
    rw [val] at size
    exact Nat.le_trans (M.uniform_labels _) size
  have ⟨macro4,macro5⟩ := outer w wp Q.coarse macroWidth
  have area : Q.labels.card*w^4≤2*M.cols.card :=
    Nat.le_trans (M.uniform_area wp4) (by omega)
  let p := charging k
  have pp : 1≤p := Nat.pow_pos (by decide)
  have bump : charging (k+1)=64*p := by simp [p,charging,pow_succ,Nat.mul_comm]
  constructor
  · intro safe
    have bound := macro4 (Q.safe_coarse safe)
    change Q.coarse.mass≤p*Q.globalNames.card+p*w^2*Q.labels.card at bound
    have upper := Nat.le_trans bound (Nat.add_le_add_left (slab_fee wp (by decide : 2≤4) area p) _)
    rw [bump]
    apply Q.four safe (64*p) (64*p*j^2) p ((2*p)*M.cols.card) _
      (fun i _=>by simpa only [bump] using (inner _ (small i)).1 (Q.safe_local safe i))
      upper (by omega) (extra_four p j M.cols.card pp)
  · intro safe
    have bound := macro5 (Q.safe_coarse safe)
    change Q.coarse.mass≤(16*p)*Q.globalNames.card+(16*p)*w^4*Q.labels.card at bound
    have upper := Nat.le_trans bound (Nat.add_le_add_left (slab_fee wp (by decide : 4≤4) area (16*p)) _)
    rw [bump]
    apply Q.five safe (16*(64*p)) (16*(64*p)*j^4) (64*p) (64*p*j^2) (16*p) ((2*(16*p))*M.cols.card) _
      (fun i _=>by simpa only [bump] using (inner _ (small i)).2 (Q.safe_local safe i))
      (fun i _=>by simpa only [bump] using (inner _ (small i)).1 (Q.safe_start safe (by decide) i))
      (fun i _=>by simpa only [bump] using (inner _ (small i)).1 (Q.safe_end safe (by decide) i))
      upper (by omega) (extra_five p j M.cols.card pp)

theorem stages (k : Nat) : ∀j,1≤j → Stage k j := by
  induction k with
  | zero => exact first_stage
  | succ k ih =>
    intro j pos
    cases j with
    | zero => omega
    | succ j =>
      induction j with
      | zero => exact reset_stage k (ih 2 (by decide))
      | succ j inr => exact next_stage k (j+1) (by omega) (inr (by omega)) ih

theorem diagonal_square {β : Type} [LinearOrder β] (M : Matrix β) (m : Nat) (few : M.cols.card≤m) :
    (M.Safe 4 → M.Tariff (64^(alpha0 m)) (64^(alpha0 m))) ∧
    (M.Safe 5 → M.Tariff (16*64^(alpha0 m)) (16*64^(alpha0 m))) := by
  let r := alpha0 m
  have rp : 1≤r := (invAck_spec m).1
  have eq : r-1+1=r := by omega
  have high : m≤ackermann r 1 := (invAck_spec m).2.1
  have ap : 1≤ackermann r 1 := Nat.le_trans (by decide : 1≤2) (by simpa using ack_ge_two_mul r 1 (by decide))
  have width : M.cols.card ≤ (ackermann (r-1+1) 1)^4 := by
    rw [eq]
    have one : ackermann r 1≤(ackermann r 1)^4 := by simpa only [pow_one] using
      (Nat.pow_le_pow_right ap (by decide : 1≤4))
    exact few.trans (high.trans one)
  simpa only [charging,eq,one_pow,Nat.mul_one,r] using stages (r-1) 1 (by decide) M width

#print axioms diagonal_square
end
end TraversalDS.Matrix
