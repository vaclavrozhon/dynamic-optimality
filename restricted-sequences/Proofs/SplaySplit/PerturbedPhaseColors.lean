import SplaySplit.PerturbedPhaseSweep
import SplaySplit.PerturbedPhysicalMeters

namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.Arm SplayLaminar.Arm.Capped SplaySplit.Perturbed.Packet
open SplayLaminar.Packet (palette phaseDate phase_ends)
noncomputable section
namespace PhaseSweep
variable {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} {P : ProperBand H lo hi a b} (A : PhaseSweep P)

theorem word_colors (f : Nat → Nat) (mono : Monotone f) (one : A.sweep.Singles f) :
    (∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card) ≤
      (palette (A.sweep.state 0) f).card +
        (∑ i, ((A.sweep.step i).roots.image f).card) + A.sweep.farCells f := by
  let bill := fun i => ((A.sweep.step i).retiredNames.image f).card +
    ((A.sweep.step i).roots.image f).card + (colors f (A.sweep.step i).farVisits).card
  have row (i : Fin n) (im : i ∈ during a b) :
      (colors f (H.rowHits i (lo i.castSucc) hi)).card ≤ bill i := by
    have clock := ((phase_ends P.ordered i).1 im).1
    have floor : A.sweep.cut i.castSucc = lo i.castSucc := (A.cuts _).trans (congrArg lo clock)
    have tree : A.sweep.state i.castSucc = clip (A.sweep.cut i.castSucc) hi (H.tree i.castSucc) :=
      (A.states i.castSucc).trans (by rw [clock])
    have actual : (A.sweep.step i).Original (H.tree i.castSucc) (H.query i) (H.packing i) True := by
      simpa only [im] using A.real i
    have paid := SweepRow.original_colors (H.bst i.castSucc) (H.present i) (H.path i) actual tree
      (fun small => by rw [floor] at small ⊢; exact P.left_idle i im small) f
    simpa only [floor, BranchTrace.rowHits, bill] using paid
  have total : (∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card) ≤ ∑ i, bill i :=
    (sum_le_sum row).trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  simp only [bill, sum_add_distrib] at total
  have retired := A.sweep.retired_colors f mono one
  unfold Sweep.farCells
  omega

end PhaseSweep
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.PhaseSweep.word_colors
