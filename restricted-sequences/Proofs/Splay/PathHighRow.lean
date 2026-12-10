import Splay.PathMirrorShapes

/-! Project an actual maximum search onto the two fixed arms, transporting
the successful minimum-search calculation through bounded rank reversal. -/
namespace DequeSplay.StaticPath
open SplayTree Relaxed RootPreparation

private theorem inv_member {N k : Nat} {T : BinaryTree Nat} :
    k∈invT N T ↔ ∃a∈T,N-a=k := by
  simp only [BinaryTree.mem_iff_mem_toKeyList,inv_keys,List.mem_map,List.mem_reverse]

theorem high_row {lo hi cut N : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (member : hi∈T)
    (range : lo≤hi) (pos : 0<hi) (bound : hi≤N) (cap : cut<N) (high : cut<hi)
    (bounded : ∀k∈T,k≤N) (guards : List Nat) (two : guards.length≤2)
    (outer : ∀k∈T,k<lo ∨ hi<k → k∈guards) :
    let pre:=clip lo hi T
    let post:=clip lo (hi-1) (splay T hi)
    ∃fee, Row 4 (below cut pre) (below cut post) 0 ∧
      Row 4 (aboveFlip cut (N-·) pre) (aboveFlip cut (N-·) post) fee ∧
      (descend T hi).2.length+1+2*(rightDepth (below cut post)+rightDepth (aboveFlip cut (N-·) post))≤
        2*fee+2*(rightDepth (below cut pre)+rightDepth (aboveFlip cut (N-·) pre))+10 := by
  dsimp only
  have mem : N-hi∈invT N T := inv_member.mpr ⟨hi,member,rfl⟩
  have out : ∀k∈invT N T,k<N-hi ∨ N-lo<k → k∈guards.map (N-·) := by
    intro k m off
    obtain ⟨a,am,rfl⟩:= inv_member.mp m
    have aN:=bounded a am
    exact List.mem_map.mpr ⟨a,outer a am (by omega),rfl⟩
  obtain ⟨fee,right,left,budget⟩:=low_row (x:=N-hi) (hi:=N-lo) (cut:=N-1-cut)
    (invT N T) (inv_bst bst bounded) mem (by omega) (by omega) (N-·) (guards.map (N-·)) (by simpa using two) out
  have after := splay_bounded T bounded hi
  have front := clip_reflect (lo:=lo) (hi:=hi) T bounded (by omega) bound
  have back := clip_reflect (lo:=lo) (hi:=hi-1) (splay T hi) after (by omega) (by omega)
  have next : N-hi+1 = N-(hi-1) := by omega
  have a := flip_cuts cap (clip lo hi T) (clip_bounded T bounded)
  have b := flip_cuts cap (clip lo (hi-1) (splay T hi)) (clip_bounded _ after)
  rw [inv_splay bound bounded,next,front,back,a.1,b.1] at right
  rw [inv_splay bound bounded,next,front,back,a.2,b.2] at left
  rw [inv_splay bound bounded,next,front,back,a.1,a.2,b.1,b.2,inv_descend bound bounded] at budget
  simp only [List.length_map] at budget
  exact ⟨fee,left,right,by omega⟩

end DequeSplay.StaticPath
