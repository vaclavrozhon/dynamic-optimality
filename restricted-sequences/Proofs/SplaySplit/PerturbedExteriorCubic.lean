import SplaySplit.PerturbedBandPalette

/-! A common polynomial format for exterior and proper split tariffs. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem virgin_estimate (t q V g : Nat) (positive : 1 ≤ t) :
    t * (15 * q) + 4 * V + 4 * t * g * (1 + Nat.clog 2 t) ≤
      16 * (t^4 * (g + 1) + t^2 * (q + 1) + V) := by
  have exp : t ≤ 2^t := Nat.le_of_lt Nat.lt_two_pow_self
  have lg := Nat.clog_le_of_le_pow exp
  have square : t ≤ t^2 := by nlinarith
  have fourth : t^2 ≤ t^4 := Nat.pow_le_pow_right positive (by decide)
  have palette := Nat.mul_le_mul_right g fourth
  have credit := Nat.mul_le_mul_left (4 * t * g) (show 1 + Nat.clog 2 t ≤ 2 * t by omega)
  have rows := Nat.mul_le_mul_right q square
  nlinarith only [palette, credit, rows, Nat.zero_le (t^2 * q), Nat.zero_le V,
    Nat.zero_le (t^4 * g), Nat.zero_le (t^4), Nat.zero_le (t^2)]

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

theorem exterior_cubic {lo hi : Nat} (bounds : lo ≤ hi)
    (a b : Fin (n + 1)) (period : a ≤ b)
    (out : ∀ i ∈ during a b, H.query i < lo ∨ hi < H.query i)
    (kept : ∀ i ∈ during a b, H.KeepsBand i lo hi)
    (f : Nat → Nat) (mono : Monotone f) (t : Nat) (positive : 1 ≤ t) :
    t * (∑ i ∈ during a b, (colors f (H.rowHits i lo hi)).card) ≤
      16 * (t^4 * ((palette (clip lo hi (H.tree a)) f).card + 1) +
        t^2 * ((∑ i ∈ during a b, H.positive i lo hi) +
          (∑ i ∈ during a b, H.singleFee i lo hi) + 1) +
          ∑ i ∈ during a b, (H.rowHits i lo hi).length) := by
  let U := H.footprint a b lo hi
  let g := (palette (clip lo hi (H.tree a)) f).card
  let q := (∑ i ∈ during a b, H.positive i lo hi) +
    (∑ i ∈ during a b, H.singleFee i lo hi)
  let V := ∑ i ∈ during a b, (H.rowHits i lo hi).length
  have raw := H.color_span bounds a b period out kept f mono U
    (fun i im y hit => mem_biUnion.2 ⟨i, im, List.mem_toFinset.2 hit⟩) t positive
  have size := H.footprint_size a b lo hi
  have labels := card_le_card (H.footprint_palette a b lo hi f)
  change U.card ≤ V at size
  change (U.image f).card ≤ g at labels
  have first := Nat.mul_le_mul_left 4 size
  have second := Nat.mul_le_mul_right (1 + Nat.clog 2 t) (Nat.mul_le_mul_left (4 * t) labels)
  have fees := Nat.mul_le_mul_left t (show
      15 * (∑ i ∈ during a b, H.positive i lo hi) +
        2 * (∑ i ∈ during a b, H.singleFee i lo hi) ≤ 15 * q by
      dsimp [q]; omega)
  have sample : t * (∑ i ∈ during a b, (colors f (H.rowHits i lo hi)).card) ≤
      t * (15 * q) + 4 * V + 4 * t * g * (1 + Nat.clog 2 t) := by
    dsimp only [q, g, V] at first second fees ⊢
    omega
  exact sample.trans (virgin_estimate t q V g positive)

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.exterior_cubic
