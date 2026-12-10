import SplaySplit.PerturbedCenteredCut

/-! Palette and key support under genuine component shrinkage. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

theorem clip_key_back {a b : Fin (n + 1)} (time : a ≤ b)
    {lo hi lower upper y : Nat} (floor : lo ≤ lower) (cap : upper ≤ hi)
    (member : y ∈ (clip lower upper (H.tree b)).inorder) :
    y ∈ (clip lo hi (H.tree a)).inorder := by
  rw [clip_filter _ (H.bst b)] at member
  obtain ⟨old, within⟩ := List.mem_filter.1 member
  have alive := H.keys_antitone y time (mem_iff_mem_toKeyList.2 old)
  have bounds := of_decide_eq_true within
  rw [clip_filter _ (H.bst a)]
  exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 alive, decide_eq_true
    ⟨floor.trans bounds.1, bounds.2.trans cap⟩⟩

theorem palette_restrict {a b : Fin (n + 1)} (time : a ≤ b)
    {lo hi lower upper : Nat} (floor : lo ≤ lower) (cap : upper ≤ hi) (f : Nat → Nat) :
    palette (clip lower upper (H.tree b)) f ⊆ palette (clip lo hi (H.tree a)) f := by
  intro c cm
  obtain ⟨y, ym, fy⟩ := List.mem_map.1 (List.mem_toFinset.1 cm)
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨y, H.clip_key_back time floor cap ym, fy⟩)

end BranchTrace
end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.BranchTrace.palette_restrict
