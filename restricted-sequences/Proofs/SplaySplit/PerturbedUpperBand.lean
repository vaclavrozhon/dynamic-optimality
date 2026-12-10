import SplaySplit.PerturbedFeeReflection
import SplaySplit.PerturbedProperColor

/-! The maximum-source counterpart of a proper split arm. Reflection
preserves the real retained daughters, native visits, and color counts. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet (palette)
open SplaySplit.Perturbed.Packet (physicalConstant)
noncomputable section
attribute [local instance] Classical.propDecidable

structure UpperBand {n : Nat} (H : BranchTrace n) (low : Nat)
    (top : Fin (n + 1) → Nat) (a b : Fin (n + 1)) : Prop where
  ordered : a ≤ b
  bounds : ∀ i ∈ during a b, low ≤ top i.castSucc
  right_idle : ∀ i ∈ during a b, top i.castSucc < H.query i → H.rowHits i low (top i.castSucc) = []
  outside : ∀ i ∈ during a b, (H.query i < low ∨ top i.castSucc < H.query i) →
    top i.succ = top i.castSucc
  inside : ∀ i ∈ during a b, low ≤ H.query i → H.query i ≤ top i.castSucc →
    top i.succ = H.query i - 1 ∧ 0 < H.query i
  retained : ∀ i ∈ during a b, H.KeepsBand i low (top i.succ)

namespace UpperBand
variable {n low N : Nat} {H : BranchTrace n} {top : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} (P : UpperBand H low top a b)

include P in
theorem reflected (bound : ∀ y ∈ H.tree 0, y ≤ N) (ln : low ≤ N)
    (tn : ∀ s, top s ≤ N) :
    ProperBand (H.mirrored bound) (fun s => N - top s) (N - low) a b := by
  have wn (i : Fin n) := H.bounded bound i.castSucc _ (H.present i)
  refine ⟨P.ordered, ?_, ?_, ?_, ?_, ?_⟩
  · intro i im
    exact Nat.sub_le_sub_left (P.bounds i im) N
  · intro i im beyond
    change N - H.query i < N - top i.castSucc at beyond
    have idle := P.right_idle i im (by have := wn i; omega)
    exact List.map_eq_nil_iff.1 ((H.mirror_row_names bound ln (tn i.castSucc) i).trans idle)
  · intro i im exterior
    change N - H.query i < N - top i.castSucc ∨ N - low < N - H.query i at exterior
    exact congrArg (N - ·) (P.outside i im (by have := wn i; have := tn i.castSucc; omega))
  · intro i im lower upper
    change N - top i.castSucc ≤ N - H.query i at lower
    change N - H.query i ≤ N - low at upper
    obtain ⟨move, positive⟩ := P.inside i im (by have := wn i; omega)
      (by have := wn i; have := tn i.castSucc; omega)
    change N - top i.succ = N - H.query i + 1
    rw [move]
    have := wn i
    omega
  · intro i im
    exact H.mirror_keeps bound ln (tn i.succ) i (P.retained i im)

include P in
theorem cubic (bound : ∀ y ∈ H.tree 0, y ≤ N) (ln : low ≤ N)
    (tn : ∀ s, top s ≤ N) (f : Nat → Nat) (mono : Monotone f)
    (single : ∀ i ∈ during a b, low ≤ H.query i → H.query i ≤ top i.castSucc →
      ∀ y ∈ (clip low (top a) (H.tree a)).inorder, f y = f (H.query i) → y = H.query i)
    (t : Nat) (positive : 1 ≤ t) :
    t * (∑ i ∈ during a b, (colors f (H.rowHits i low (top i.castSucc))).card) ≤
      physicalConstant * (t^4 * ((palette (clip low (top a) (H.tree a)) f).card + 1) +
        t^2 * ((∑ i ∈ during a b, H.positive i low (top i.castSucc)) +
          (∑ i ∈ during a b, H.singleFee i low (top i.castSucc)) + 1) +
          ∑ i ∈ during a b, (H.rowHits i low (top i.castSucc)).length) := by
  have wn (i : Fin n) := H.bounded bound i.castSucc _ (H.present i)
  have eligible : ∀ i ∈ during a b,
      N - top i.castSucc ≤ (H.mirrored bound).query i → (H.mirrored bound).query i ≤ N - low →
      ∀ p ∈ (clip (N - top a) (N - low) ((H.mirrored bound).tree a)).inorder,
        SplayLaminar.Packet.Mirror.color N f p = SplayLaminar.Packet.Mirror.color N f ((H.mirrored bound).query i) →
          p = (H.mirrored bound).query i := by
    intro i im lower upper p pm same
    change N - top i.castSucc ≤ N - H.query i at lower
    change N - H.query i ≤ N - low at upper
    obtain ⟨pn, old⟩ := H.mirror_clip_member bound ln (tn a) a pm
    have fp := mono (Nat.sub_le N p)
    have fw := mono (wn i)
    change f N - f (N - p) = f N - f (N - (N - H.query i)) at same
    rw [Nat.sub_sub_self (wn i)] at same
    have back := single i im (by have := wn i; omega)
      (by have := wn i; have := tn i.castSucc; omega) _ old (by omega)
    change p = N - H.query i
    omega
  have raw := (P.reflected bound ln tn).cubic (SplayLaminar.Packet.Mirror.color N f) (SplayLaminar.Packet.Mirror.color_mono N f mono)
    eligible t positive
  have prices (i : Fin n) := H.mirror_row_colors bound ln (tn i.castSucc) i f mono
  have volumes (i : Fin n) : ((H.mirrored bound).rowHits i (N - top i.castSucc) (N - low)).length =
      (H.rowHits i low (top i.castSucc)).length := by
    simpa using congrArg List.length (H.mirror_row_names bound ln (tn i.castSucc) i)
  have positives (i : Fin n) : (H.mirrored bound).positive i (N - top i.castSucc) (N - low) =
      H.positive i low (top i.castSucc) := by
    simp only [BranchTrace.positive, ←List.length_eq_zero_iff, volumes]
  have fees (i : Fin n) := H.mirror_singleFee bound ln (tn i.castSucc) i
  simp only [prices, volumes, positives, fees] at raw
  have startup := H.mirror_palette bound ln (tn a) a f
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right startup 1)) _) _))

end UpperBand
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.UpperBand.reflected
#print axioms SplaySplit.Perturbed.UpperBand.cubic
