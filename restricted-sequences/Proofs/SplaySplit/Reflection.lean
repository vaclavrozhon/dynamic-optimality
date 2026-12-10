import SplaySplit.RetainedBand
import SplayLaminar.PacketMirrorColors

/-! Order reflection of a literal destructive split branch. The whole
execution, including the selected real daughter, is reflected. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n N : Nat} (H : BranchTrace n)

theorem bounded (bound : ∀ y ∈ H.tree 0, y ≤ N) (s : Fin (n + 1)) :
    ∀ y ∈ H.tree s, y ≤ N :=
  fun y member => bound y (H.keys_antitone y (Fin.zero_le s) member)

def mirrored (bound : ∀ y ∈ H.tree 0, y ≤ N) : BranchTrace n where
  tree := fun s => invT N (H.tree s)
  query := fun i => N - H.query i
  initial_bst := inv_bst H.initial_bst bound
  present := by
    intro i
    rw [mem_iff_mem_toKeyList, inv_keys]
    exact List.mem_map.2 ⟨H.query i, List.mem_reverse.2 (mem_iff_mem_toKeyList.1 (H.present i)), rfl⟩
  split := by
    intro i
    obtain ⟨l, r, result, next⟩ := H.split i
    refine ⟨invT N r, invT N l, ?_, ?_⟩
    · rw [inv_splay (H.bounded bound i.castSucc _ (H.present i)) (H.bounded bound i.castSucc), result]
      rfl
    · rcases next with left | right
      · exact .inr (congrArg (invT N) left)
      · exact .inl (congrArg (invT N) right)

theorem mirror_keeps (bound : ∀ y ∈ H.tree 0, y ≤ N)
    {lo hi : Nat} (ln : lo ≤ N) (hn : hi ≤ N) (i : Fin n)
    (kept : H.KeepsBand i lo hi) :
    (H.mirrored bound).KeepsBand i (N - hi) (N - lo) := by
  change clip (N - hi) (N - lo) (invT N (H.tree i.succ)) =
    clip (N - hi) (N - lo) (splay (invT N (H.tree i.castSucc)) (N - H.query i))
  rw [inv_splay (H.bounded bound i.castSucc _ (H.present i)) (H.bounded bound i.castSucc),
    clip_reflect _ (H.bounded bound i.succ) ln hn,
    clip_reflect _ (splay_bounded _ (H.bounded bound i.castSucc) _) ln hn]
  exact congrArg (reflect N) kept

theorem mirror_row_names (bound : ∀ y ∈ H.tree 0, y ≤ N)
    {lo hi : Nat} (ln : lo ≤ N) (hn : hi ≤ N) (i : Fin n) :
    ((H.mirrored bound).rowHits i (N - hi) (N - lo)).map (N - ·) = H.rowHits i lo hi :=
  inv_hits _ (H.bounded bound i.castSucc _ (H.present i)) hn ln (H.bounded bound i.castSucc)

theorem mirror_row_colors (bound : ∀ y ∈ H.tree 0, y ≤ N)
    {lo hi : Nat} (ln : lo ≤ N) (hn : hi ≤ N) (i : Fin n)
    (f : Nat → Nat) (mono : Monotone f) :
    (colors (Mirror.color N f) ((H.mirrored bound).rowHits i (N - hi) (N - lo))).card =
      (colors f (H.rowHits i lo hi)).card :=
  (Mirror.reverse_palette N f mono _).trans
    (congrArg (fun xs => (colors f xs).card) (H.mirror_row_names bound ln hn i))

theorem mirror_clip_member (bound : ∀ y ∈ H.tree 0, y ≤ N)
    {lo hi p : Nat} (ln : lo ≤ N) (hn : hi ≤ N) (s : Fin (n + 1))
    (member : p ∈ (clip (N - hi) (N - lo) ((H.mirrored bound).tree s)).inorder) :
    p ≤ N ∧ N - p ∈ (clip lo hi (H.tree s)).inorder := by
  change p ∈ (clip (N - hi) (N - lo) (invT N (H.tree s))).inorder at member
  rw [clip_filter _ (inv_bst (H.bst s) (H.bounded bound s))] at member
  obtain ⟨key, within⟩ := List.mem_filter.1 member
  have limits := of_decide_eq_true within
  rw [inv_keys] at key
  obtain ⟨y, ym, eq⟩ := List.mem_map.1 key
  have old := List.mem_reverse.1 ym
  have yn := H.bounded bound s _ (mem_iff_mem_toKeyList.2 old)
  have pn : p ≤ N := by omega
  have back : N - p = y := by omega
  rw [back, clip_filter _ (H.bst s)]
  refine ⟨pn, List.mem_filter.2 ⟨old, decide_eq_true ?_⟩⟩
  change N - hi ≤ p ∧ p ≤ N - lo at limits
  omega

theorem mirror_palette (bound : ∀ y ∈ H.tree 0, y ≤ N)
    {lo hi : Nat} (ln : lo ≤ N) (hn : hi ≤ N) (s : Fin (n + 1)) (f : Nat → Nat) :
    (palette (clip (N - hi) (N - lo) ((H.mirrored bound).tree s)) (Mirror.color N f)).card ≤
      (palette (clip lo hi (H.tree s)) f).card := by
  let C := palette (clip lo hi (H.tree s)) f
  have sub : palette (clip (N - hi) (N - lo) ((H.mirrored bound).tree s)) (Mirror.color N f) ⊆
      C.image (f N - ·) := by
    intro c cm
    obtain ⟨p, pm, eq⟩ := List.mem_map.1 (List.mem_toFinset.1 cm)
    have back := (H.mirror_clip_member bound ln hn s pm).2
    exact mem_image.2 ⟨f (N - p), List.mem_toFinset.2 (List.mem_map_of_mem back), eq⟩
  exact (card_le_card sub).trans card_image_le

end BranchTrace
end
end SplaySplit
#print axioms SplaySplit.BranchTrace.mirrored
#print axioms SplaySplit.BranchTrace.mirror_keeps
#print axioms SplaySplit.BranchTrace.mirror_row_colors
#print axioms SplaySplit.BranchTrace.mirror_palette
