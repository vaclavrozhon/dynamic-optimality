import SplaySplit.PhaseSweep
import SplayLaminar.PacketMarkedFar

/-! A uniform colored far tariff on the abstract sweep extracted from
literal destructive Splay. All own and exterior positive rows use the
same physical row meter. No fixed-dictionary history is substituted. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.Arm SplayLaminar.Arm.Capped SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

namespace PhaseSweep
variable {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} {P : ProperBand H lo hi a b} (A : PhaseSweep P)

theorem far_bill (f : Nat → Nat) (mono : Monotone f) (C : Finset Nat)
    (cover : ∀ y ∈ (A.sweep.state 0).inorder, f y ∈ C) (K : Nat) :
    (K + 1) * A.sweep.farCells f ≤
      (K + 1) * (3 * (C.card * K) + 7 * A.sweep.positives) + 2 * A.sweep.farVolume := by
  let charge := fun i : Fin n => if hi < H.query i then
      (K + 1) * (7 * H.positive i (lo i.castSucc) hi) + 2 * (H.rowHits i (lo i.castSucc) hi).length
    else if lo i.castSucc ≤ H.query i then (K + 1) * 5 else 0
  have far (i : Fin n) (im : i ∈ during a b) (right : hi < H.query i) :
      (A.sweep.step i).farVisits = H.rowHits i (lo i.castSucc) hi := by
    have floor : A.sweep.cut i.castSucc = lo i.castSucc :=
      (A.cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
    simpa [im, right, floor, BranchTrace.rowHits] using (A.real i).farVisits
  have palette (i : Fin n) (im : i ∈ during a b) (right : hi < H.query i)
      (y : Nat) (ym : y ∈ H.rowHits i (lo i.castSucc) hi) : f y ∈ C := by
    apply cover y
    exact ((A.sweep.inventory i.castSucc y).1
      ((A.sweep.step i).far_present ((far i im right).symm ▸ ym))).1
  have native := P.far_tariff f mono C K palette
  have cells : A.sweep.farCells f = ∑ i ∈ during a b, if hi < H.query i then
      (colors f (H.rowHits i (lo i.castSucc) hi)).card else 0 := by
    unfold Sweep.farCells
    have sumDuring (F : Fin n → Nat) :
        (∑ i ∈ during a b, F i) = ∑ i, if i ∈ during a b then F i else 0 := by
      rw [←Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [sumDuring]
    apply sum_congr rfl
    intro i _
    by_cases im : i ∈ during a b
    · by_cases right : hi < H.query i
      · simp [im, right, far i im right]
      · simp [(A.real i).farVisits, im, right, colors]
    · simp [(A.real i).farVisits, im, colors]
  have row (i : Fin n) (im : i ∈ during a b) :
      charge i ≤ (K + 1) * (7 * (A.sweep.step i).positiveRows) +
        2 * (A.sweep.step i).farVisits.length := by
    by_cases right : hi < H.query i
    · have visits := far i im right
      have noSource : (A.sweep.step i).source = none := by
        simp [(A.real i).source, right.not_ge]
      have own : (A.sweep.step i).paidOwn = 0 := by rw [SweepRow.own_eq, noSource]; rfl
      simp [charge, right, SweepRow.positiveRows, BranchTrace.positive, own, visits]
    · by_cases lower : lo i.castSucc ≤ H.query i
      · have floor : A.sweep.cut i.castSucc = lo i.castSucc :=
          (A.cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
        have source : (A.sweep.step i).source = some (H.query i) := by
          simp [(A.real i).source, im, floor, lower, Nat.le_of_not_gt right]
        have own : (A.sweep.step i).paidOwn = 1 := by rw [SweepRow.own_eq, source]; rfl
        have positive : 1 ≤ (A.sweep.step i).positiveRows := by
          simp [SweepRow.positiveRows, own]
        simp only [charge, ite_eq_right right, ite_eq_left lower]
        have bound := Nat.mul_le_mul_left (K + 1) (Nat.mul_le_mul_left 7 positive)
        omega
      · simp [charge, right, lower]
  have charges : (∑ i ∈ during a b, charge i) ≤
      (K + 1) * (7 * A.sweep.positives) + 2 * A.sweep.farVolume := by
    have first := (sum_le_sum row).trans (sum_le_univ_sum_of_nonneg
      (fun i => Nat.zero_le ((K + 1) * (7 * (A.sweep.step i).positiveRows) +
        2 * (A.sweep.step i).farVisits.length)))
    simpa only [sum_add_distrib, ←Finset.mul_sum, Sweep.positives, Sweep.farVolume] using first
  rw [←cells] at native
  change (K + 1) * A.sweep.farCells f ≤ (K + 1) * (3 * (C.card * K)) +
    ∑ i ∈ during a b, charge i at native
  exact (native.trans (Nat.add_le_add_left charges _)).trans_eq (by ring)

theorem fine_far_bill (Z : Finset Nat) (K : Nat) :
    (K + 1) * A.sweep.farCells (SplayLaminar.GapProjection.fineColor Z) ≤
      (K + 1) * (3 * ((Z.card + 1) * K) + 7 * A.sweep.positives) + 2 * A.sweep.farVolume := by
  have cover (y : Nat) (_ : y ∈ (A.sweep.state 0).inorder) :
      SplayLaminar.GapProjection.fineColor Z y ∈ range (Z.card + 1) :=
    mem_range.2 (Nat.lt_succ_of_le (card_filter_le _ _))
  simpa using A.far_bill (SplayLaminar.GapProjection.fineColor Z)
    (SplayLaminar.GapProjection.fine_monotone Z) _ cover K

end PhaseSweep
end
end SplaySplit
#print axioms SplaySplit.PhaseSweep.far_bill
#print axioms SplaySplit.PhaseSweep.fine_far_bill
