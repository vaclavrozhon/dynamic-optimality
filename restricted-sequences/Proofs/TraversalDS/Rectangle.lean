module
public import TraversalDS.Ackermann
public import TraversalDS.Endpoints

/-! Sparse rectangular bound on five disjoint two-symbol formations.
The column coefficient is one. All ordinal dependence falls on names. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset SplayTree
noncomputable section
variable {β : Type} [LinearOrder β] (M : Matrix β)

theorem rectangle (safe : M.Safe 5) :
    M.mass ≤ M.cols.card + 200*64^(alpha0 (4*M.names.card+1))*M.names.card := by
  let Q := M.tipGroups
  let p := 64^(alpha0 (4*M.names.card+1))
  by_cases empty : M.names.card=0
  · have z := M.trivial_area;rw [empty,Nat.zero_mul] at z
    omega
  have pos : 1≤M.names.card := by omega
  have pp : 1≤p := Nat.pow_pos (by decide)
  have square := (diagonal_square Q.coarse _ M.tip_groups_count).2 (Q.safe_coarse safe)
  change Q.coarse.mass ≤ 16*p*Q.globalNames.card + 16*p*Q.labels.card at square
  have ng := Finset.card_le_card Q.global_sub
  have qm : Q.labels.card≤5*M.names.card := Nat.le_trans M.tip_groups_count (by omega)
  have nfee := Nat.mul_le_mul_left (16*p) ng
  have qfee := Nat.mul_le_mul_left (16*p) qm
  have up : Q.coarse.mass≤0*Q.globalNames.card+(96*p)*M.names.card := by
    rw [Nat.zero_mul,Nat.zero_add]
    calc
      _ ≤ 16*p*M.names.card+16*p*(5*M.names.card) := square.trans (Nat.add_le_add nfee qfee)
      _ = _ := by ring
  have cost := Q.five safe 2 0 1 0 0 ((96*p)*M.names.card) (M.cols.card+2*((96*p)*M.names.card))
    (fun i _=>tariff_mono (M:=Q.on (Q.locals i) i) (tip_local M i) (by decide) le_rfl)
    (fun i _=>tip_first M i) (fun i _=>tip_last M i) up (by decide) (by simp)
  change _≤M.cols.card+200*p*M.names.card
  have term : 2*M.names.card+2*((96*p)*M.names.card)≤(200*p)*M.names.card := by
    calc
      _=(2+192*p)*M.names.card := by ring
      _≤_ := Nat.mul_le_mul_right _ (by omega)
  omega

#print axioms rectangle
end
end TraversalDS.Matrix
