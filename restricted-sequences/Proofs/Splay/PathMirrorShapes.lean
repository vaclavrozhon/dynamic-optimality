import Splay.PathReflection
import Splay.PathRow

namespace DequeSplay.StaticPath
open SplayTree

def reflect (N : Nat) : Tree→Tree
  | .nil => .nil
  | .node k l r => .node (N-k) (reflect N r) (reflect N l)

theorem clip_void {lo hi : Nat} (past : hi<lo) (T : BinaryTree Nat) : clip lo hi T=.nil := by
  induction T with
  | nil => rfl
  | node k l r il ir => by_cases low:k<lo <;> simp [clip,low,il,ir,show ¬k<lo → hi<k by omega] 

theorem clip_reflect {N lo hi : Nat} (T : BinaryTree Nat) (b : ∀k∈T,k≤N) (lN : lo≤N) (hN : hi≤N) :
    clip (N-hi) (N-lo) (invT N T)=reflect N (clip lo hi T) := by
  by_cases range:lo≤hi
  · induction T with
    | nil => rfl
    | node k l r il ir =>
      have bk:=b k .here
      have bl : ∀k∈l,k≤N:=fun k m=>b k (BinaryTree.mem_node_iff.mpr (.inr (.inl m)))
      have br : ∀k∈r,k≤N:=fun k m=>b k (BinaryTree.mem_node_iff.mpr (.inr (.inr m)))
      by_cases small:k<lo
      · simp [invT,clip,small,show ¬N-k<N-hi by omega,show N-lo<N-k by omega,ir br]
      · by_cases high:hi<k
        · simp [invT,clip,small,high,show N-k<N-hi by omega,il bl]
        · simp [invT,clip,small,high,show ¬N-k<N-hi by omega,show ¬N-lo<N-k by omega,reflect,il bl,ir br]
  · rw [clip_void (by omega),clip_void (by omega)];rfl

theorem flip_cuts {N cut : Nat} (hc : cut<N) (t : Tree) (bounded : ∀k∈t.inorder,k≤N) :
    below (N-1-cut) (reflect N t)=aboveFlip cut (N-·) t ∧
    aboveFlip (N-1-cut) (N-·) (reflect N t)=below cut t := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | node k l r il ir =>
    have kn:=bounded k (by simp [Tree.inorder])
    have bl : ∀k∈l.inorder,k≤N:=fun k m=>bounded k (by simp [Tree.inorder,m])
    have br : ∀k∈r.inorder,k≤N:=fun k m=>bounded k (by simp [Tree.inorder,m])
    obtain ⟨bl₁,bl₂⟩:=il bl
    obtain ⟨br₁,br₂⟩:=ir br
    by_cases low:k≤cut
    · simp [below,aboveFlip,reflect,low,show ¬N-k≤N-1-cut by omega,bl₂,br₁,br₂,show N-(N-k)=k by omega]
    · simp [below,aboveFlip,reflect,low,show N-k≤N-1-cut by omega,bl₁,bl₂,br₁]

theorem clip_bounded {N lo hi : Nat} (T : BinaryTree Nat) (b : ∀k∈T,k≤N) : ∀k∈(clip lo hi T).inorder,k≤N := by
  intro k m
  exact b k (BinaryTree.mem_iff_mem_toKeyList.mpr ((clip_sublist lo hi T).subset m))

theorem splay_bounded {N : Nat} (T : BinaryTree Nat) (b : ∀k∈T,k≤N) (x : Nat) : ∀k∈splay T x,k≤N := by
  intro k m
  have klist:=BinaryTree.mem_iff_mem_toKeyList.mp m
  rw [toKeyList_splay] at klist
  exact b k (BinaryTree.mem_iff_mem_toKeyList.mpr klist)

end DequeSplay.StaticPath
