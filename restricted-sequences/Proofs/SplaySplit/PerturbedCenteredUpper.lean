import SplaySplit.PerturbedCenteredLower

/-! Reflect the entire centered lower-half theorem, including the first
exterior phase and its actual chronological split states. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n N : Nat} (H : BranchTrace n)

theorem upper_center_cubic {center high : Nat} (bounds : center ≤ high)
    (bound : ∀ y ∈ H.tree 0, y ≤ N) (hn : high ≤ N)
    (last : center ∈ H.tree (Fin.last n)) (f : Nat → Nat) (mono : Monotone f)
    (single : ∀ i, center ≤ H.query i → H.query i ≤ high →
      ∀ y ∈ (clip center high (H.tree 0)).inorder, f y = f (H.query i) → y = H.query i)
    (t : Nat) (positive : 1 ≤ t) :
    t * (∑ i, (colors f (H.rowHits i center high)).card) ≤
      2 * centerConstant * (t^4 * ((palette (clip center high (H.tree 0)) f).card + 1) +
        t^2 * ((∑ i, H.positive i center high) + (∑ i, H.singleFee i center high) + 1) +
          ∑ i, (H.rowHits i center high).length) := by
  have wn (i : Fin n) := H.bounded bound i.castSucc _ (H.present i)
  have centerN := bounds.trans hn
  have final : N - center ∈ (H.mirrored bound).tree (Fin.last n) := by
    change N - center ∈ invT N (H.tree (Fin.last n))
    rw [mem_iff_mem_toKeyList, inv_keys]
    exact List.mem_map.2 ⟨center, List.mem_reverse.2 (mem_iff_mem_toKeyList.1 last), rfl⟩
  have eligible : ∀ i, N - high ≤ (H.mirrored bound).query i →
      (H.mirrored bound).query i ≤ N - center →
      ∀ p ∈ (clip (N - high) (N - center) ((H.mirrored bound).tree 0)).inorder,
        Mirror.color N f p = Mirror.color N f ((H.mirrored bound).query i) →
          p = (H.mirrored bound).query i := by
    intro i lower upper p pm same
    change N - high ≤ N - H.query i at lower
    change N - H.query i ≤ N - center at upper
    obtain ⟨pn, old⟩ := H.mirror_clip_member bound centerN hn 0 pm
    have fp := mono (Nat.sub_le N p)
    have fw := mono (wn i)
    change f N - f (N - p) = f N - f (N - (N - H.query i)) at same
    rw [Nat.sub_sub_self (wn i)] at same
    have back := single i (by have := wn i; omega) (by have := wn i; omega) _ old (by omega)
    change p = N - H.query i
    omega
  have raw := (H.mirrored bound).lower_center_cubic (Nat.sub_le_sub_left bounds N) final
    (Mirror.color N f) (Mirror.color_mono N f mono) eligible t positive
  have prices (i : Fin n) := H.mirror_row_colors bound centerN hn i f mono
  have volumes (i : Fin n) : ((H.mirrored bound).rowHits i (N - high) (N - center)).length =
      (H.rowHits i center high).length := by
    simpa using congrArg List.length (H.mirror_row_names bound centerN hn i)
  have positives (i : Fin n) : (H.mirrored bound).positive i (N - high) (N - center) =
      H.positive i center high := by
    simp only [BranchTrace.positive, ←List.length_eq_zero_iff, volumes]
  have fees (i : Fin n) := H.mirror_singleFee bound centerN hn i
  simp only [prices, volumes, positives, fees] at raw
  have startup := H.mirror_palette bound centerN hn 0 f
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right startup 1)) _) _))

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.upper_center_cubic
