import Splay.PathMirrorShapes
import Splay.PathFarCut

/-! A genuine exterior ordinary splay induces a disjoint matching on a
prefix of the boundary contour of any fixed rank interval. -/
namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree

def reverseTree : Tree → Tree
  | .nil => .nil
  | .node x l r => .node x (reverseTree r) (reverseTree l)

theorem cut_view {x lo hi : Nat} (lower : x≤lo) (pos : 0<lo)
    (rangeOK : lo≤hi) (T : BinaryTree Nat) :
    aboveFlip (lo-1) id (clip x hi T)=reverseTree (clip lo hi T) := by
  induction T with
  | nil => rfl
  | node k l r il ir =>
    by_cases small : k<x
    · have h : k<lo := by omega
      simpa [clip,small,h] using ir
    · by_cases high : hi<k
      · have h : ¬k<lo := by omega
        simpa [clip,small,high,h] using il
      · by_cases low : k<lo
        · have yes : k≤lo-1 := by omega
          simpa [clip,small,high,low,aboveFlip,yes] using ir
        · have no : ¬k≤lo-1 := by omega
          simp [clip,small,high,low,aboveFlip,no,reverseTree,il,ir]

/-- Exact pre- and post-state, including any interleaved exterior or previously
visited keys on the physical search path. -/
theorem matching_from_left {x lo hi : Nat} (T : BinaryTree Nat)
    (bst : T.IsBST) (has : x∈T) (outside : x<lo) (bounds : lo≤hi) :
    ∃m : Matching, m.before=reverseTree (clip lo hi T) ∧
      m.after=reverseTree (clip lo hi (splay T x)) := by
  obtain ⟨q,pre,post,src,_⟩ := actual_near T bst has (show x≤hi by omega)
  have small : q.sourceName≤lo-1 := by omega
  have ord : q.before.Ordered := pre ▸ clip_order x hi T bst
  obtain ⟨bp,ap,_,_⟩ := q.far_spec (lo-1) id small ord
  exact ⟨_,bp.trans (pre ▸ cut_view (by omega) (by omega) bounds T),
    ap.trans (post ▸ cut_view (by omega) (by omega) bounds (splay T x))⟩

def rename (f : Nat→Nat) : Tree → Tree
  | .nil => .nil
  | .node k l r => .node (f k) (rename f l) (rename f r)

def renameMatch (f : Nat→Nat) : Matching → Matching
  | .done t => .done (rename f t)
  | .single x l m => .single (f x) (rename f l) (renameMatch f m)
  | .pair x l y r m => .pair (f x) (rename f l) (f y) (rename f r) (renameMatch f m)

@[simp] theorem renameMatch_before (f : Nat→Nat) (m : Matching) :
    (renameMatch f m).before=rename f m.before := by
  induction m <;> simp_all [renameMatch,Matching.before,rename]

@[simp] theorem renameMatch_after (f : Nat→Nat) (m : Matching) :
    (renameMatch f m).after=rename f m.after := by
  induction m <;> simp_all [renameMatch,Matching.after,rename]

theorem undo (N : Nat) (t : Tree) (b : ∀k∈t.inorder,k≤N) :
    rename (N-·) (reverseTree (reflect N t))=t := by
  induction t with
  | nil => rfl
  | node k l r il ir =>
    have low := b k (by simp [Tree.inorder])
    have bl : ∀i∈l.inorder,i≤N := fun i h=> b i (by simp [Tree.inorder,h])
    have br : ∀i∈r.inorder,i≤N := fun i h=> b i (by simp [Tree.inorder,h])
    simp [reflect,reverseTree,rename,il bl,ir br,show N-(N-k)=k by omega]

theorem matching_from_right {x lo hi : Nat} (T : BinaryTree Nat)
    (bst : T.IsBST) (has : x∈T) (outside : hi<x) (bounds : lo≤hi) :
    ∃m : Matching, m.before=clip lo hi T ∧ m.after=clip lo hi (splay T x) := by
  let N := T.toKeyList.sum + x + hi
  have b : ∀k∈T,k≤N := by
    intro k hk
    have a : k≤T.toKeyList.sum := List.single_le_sum (fun a _=>Nat.zero_le a)
      k (BinaryTree.mem_iff_mem_toKeyList.mp hk)
    dsimp [N]; omega
  have bn := b _ has
  have key : N-x∈invT N T := by
    rw [BinaryTree.mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.mpr ⟨x,List.mem_reverse.mpr (BinaryTree.mem_iff_mem_toKeyList.mp has),rfl⟩
  obtain ⟨m,ma,mb⟩:=matching_from_left (invT N T) (inv_bst bst b) key
    (lo:=N-hi) (hi:=N-lo) (by omega) (by omega)
  rw [clip_reflect T b (by omega) (by omega)] at ma
  rw [inv_splay bn b,clip_reflect (splay T x) (splay_bounded T b x) (by omega) (by omega)] at mb
  refine ⟨renameMatch (N-·) m,?_,?_⟩
  · rw [renameMatch_before,ma,undo _ _ (clip_bounded T b)]
  · rw [renameMatch_after,mb,undo _ _ (clip_bounded (splay T x) (splay_bounded T b x))]

def rightSpine : Tree → List Nat
  | .nil => []
  | .node x _ r => x :: rightSpine r

def leftSpine : Tree → List Nat
  | .nil => []
  | .node x l _ => x :: leftSpine l

def OnSurface (x : Nat) (t : Tree) : Prop := x∈rightSpine t ∨ x∈leftSpine t

@[simp] theorem right_reverse (t : Tree) : rightSpine (reverseTree t)=leftSpine t := by
  induction t <;> simp_all [reverseTree,rightSpine,leftSpine]

@[simp] theorem left_reverse (t : Tree) : leftSpine (reverseTree t)=rightSpine t := by
  induction t <;> simp_all [reverseTree,rightSpine,leftSpine]

@[simp] theorem surface_reverse (x : Nat) (t : Tree) :
    OnSurface x (reverseTree t) ↔ OnSurface x t := by simp [OnSurface,or_comm]

theorem right_shrinks (m : Matching) : (rightSpine m.after).Sublist (rightSpine m.before) := by
  induction m with
  | done => exact .refl _
  | single x l m ih => exact .cons_cons _ ih
  | pair x l y r m ih => exact .cons _ (.cons_cons _ ih)

theorem left_change (m : Matching) : leftSpine m.after=leftSpine m.before ∨
    ∃k∈rightSpine m.before,leftSpine m.after=k::leftSpine m.before := by
  cases m with
  | done => exact .inl rfl
  | single => exact .inl rfl
  | pair x l y r m => exact .inr ⟨y,by simp [Matching.before,rightSpine],rfl⟩

theorem matching_surface {x : Nat} {m : Matching} (hx : OnSurface x m.after) :
    OnSurface x m.before := by
  rcases hx with h|h
  · exact .inl ((right_shrinks m).subset h)
  · rcases left_change m with no|⟨k,km,yes⟩
    · exact .inr (no ▸ h)
    · rw [yes,List.mem_cons] at h
      exact h.elim (fun eq=>.inl (eq ▸ km)) Or.inr

/-- The physical union of the two extreme paths can only shrink during
an exterior search of the actual fixed dictionary. -/
theorem surface_splay {x lo hi z : Nat} (T : BinaryTree Nat)
    (bst : T.IsBST) (has : x∈T) (outside : x<lo ∨ hi<x) (bounds : lo≤hi)
    (survives : OnSurface z (clip lo hi (splay T x))) :
    OnSurface z (clip lo hi T) := by
  rcases outside with h|h
  · obtain ⟨m,pre,post⟩ := matching_from_left T bst has h bounds
    have h' : OnSurface z m.after := by simpa [post] using survives
    simpa [pre] using matching_surface h'
  · obtain ⟨m,pre,post⟩ := matching_from_right T bst has h bounds
    exact pre ▸ matching_surface (post ▸ survives)

#print axioms surface_splay
#print axioms matching_from_left
#print axioms matching_from_right
end SplayTraversal.Fringe
