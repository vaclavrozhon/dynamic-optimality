import SplaySplit.PerturbedSweepQuery

/-! Pure row meters for the generalized exact-plan sweep. -/
namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

theorem extra_zero (r : SweepRow hi l l' t u) (none : r.source = none) : r.extraFee = 0 := by
  cases r <;> simp_all [source,ownMatch,extraFee,extraNames]

theorem reset_le_visits (r : SweepRow hi l l' t u) (ord : t.Ordered)
    (f : Nat → Nat) (mono : Monotone f) : r.chargedFar f ≤ (colors f r.farVisits).card := by
  cases r with
  | idle | own => simp [chargedFar]
  | far m => exact reset_color_count f mono m ord none

theorem far_present (r : SweepRow hi l l' t u) {y : Nat} (seen : y ∈ r.farVisits) :
    y ∈ t.inorder := by
  cases r with
  | idle | own => contradiction
  | far m =>
    apply (spine_members _).2 y
    rw [contour_before]
    exact List.mem_append_left _ seen

end SweepRow

namespace Sweep
variable {n hi : Nat}

def farCells (H : Sweep n hi) (f : Nat → Nat) := ∑ i, (colors f (H.step i).farVisits).card
def farVolume (H : Sweep n hi) := ∑ i, (H.step i).farVisits.length
def positives (H : Sweep n hi) := ∑ i, (H.step i).positiveRows
def extraFees (H : Sweep n hi) := ∑ i, (H.step i).extraFee

theorem resets_le_colors (H : Sweep n hi) (f : Nat → Nat) (mono : Monotone f) :
    (∑ i, (H.step i).chargedFar f) ≤ H.farCells f :=
  Finset.sum_le_sum (fun i _ => (H.step i).reset_le_visits (H.ordered _) f mono)

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.SweepRow.extra_zero
#print axioms SplaySplit.Perturbed.Packet.Sweep.resets_le_colors
