import Splay.PathGuardCount
import Splay.PathNearCut

/-! A literal normal-entry-point minimum search, including all exterior frames,
projects to two bounded-gap rows at a fixed spatial cut. -/
namespace DequeSplay.StaticPath
open SplayTree Relaxed RootPreparation

theorem clip_sublist (lo hi : Nat) (T : BinaryTree Nat) : (clip lo hi T).inorder.Sublist T.toKeyList := by
  induction T with
  | nil => exact .slnil
  | node k l r il ir =>
    simp only [BinaryTree.toKeyList_node,List.append_assoc,List.singleton_append]
    unfold clip
    by_cases low:k<lo
    · simp only [low,↓reduceIte]
      exact ir.trans ((List.Sublist.cons _ (List.Sublist.refl _)).trans (List.sublist_append_right ..))
    · simp only [low,↓reduceIte]
      by_cases high:hi<k
      · simp only [high,↓reduceIte]
        exact il.trans (List.sublist_append_left ..)
      · simp only [high,↓reduceIte,Tree.inorder]
        exact il.append (List.Sublist.cons_cons k ir)

theorem clip_order (lo hi : Nat) (T : BinaryTree Nat) (bst : T.IsBST) : (clip lo hi T).Ordered :=
    ((IsBST_iff_toKeyList_sorted T).mp bst).sublist (clip_sublist lo hi T)

theorem low_row {x hi cut : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (member : x∈T)
    (xh : x≤hi) (low : x≤cut) (f : Nat→Nat) (guards : List Nat) (two : guards.length≤2)
    (outer : ∀k∈T,k<x ∨ hi<k → k∈guards) :
    let pre:=clip x hi T
    let post:=clip (x+1) hi (splay T x)
    ∃fee, Row 4 (below cut pre) (below cut post) fee ∧
      Row 4 (aboveFlip cut f pre) (aboveFlip cut f post) 0 ∧
      (descend T x).2.length+1+2*(rightDepth (below cut post)+rightDepth (aboveFlip cut f post))≤
        2*fee+2*(rightDepth (below cut pre)+rightDepth (aboveFlip cut f pre))+10 := by
  dsimp only
  obtain ⟨m,pre,post,source,holes,volume⟩:=actual_near T bst member xh
  have cap := (misses_le_guards T bst guards outer).trans two
  have lo : m.sourceName≤cut := source ▸ low
  have sorted : m.before.Ordered := pre ▸ clip_order x hi T bst
  have near:=m.near_shapes cut lo sorted
  have ns:=m.near_singles cut
  have m1:=m.mixed_le_one cut sorted
  have m3:m.singles≤3:=by omega
  have n4:(m.nearCut cut).singles≤4:=by omega
  have split:=m.split_pairs cut sorted
  have far:=far_row m cut f 4 lo sorted (by omega)
  have nearD:=(m.nearCut cut).depth
  have farD:=far_drops m cut f lo sorted
  rw [←pre,←post]
  refine ⟨(m.nearCut cut).pairs,?_,far,?_⟩
  · rw [←near.1,←near.2];exact .near _ n4
  · rw [near.1,near.2] at nearD
    omega

end DequeSplay.StaticPath
