import Splay.PathHighRow
import Splay.PathReadLedger

/-! A nonretiring static service has exactly the ordinary projected delete output
followed by a legitimate root insertion on its own arm. -/
namespace DequeSplay.StaticPath
open SplayTree Relaxed RootPreparation

theorem clip_range (lo hi : Nat) (t : BinaryTree Nat) : ∀k∈(clip lo hi t).inorder,lo≤k ∧ k≤hi := by
  induction t with
  | nil => simp [clip,Tree.inorder]
  | node k l r il ir =>
    by_cases low:k<lo
    · simpa [clip,low] using ir
    · by_cases big:hi<k
      · simpa [clip,low,big] using il
      · simp only [clip,low,big,↓reduceIte,Tree.inorder,List.mem_append,List.mem_cons]
        rintro a (h|rfl|h)
        · exact il _ h
        · omega
        · exact ir _ h

private theorem below_mem (cut : Nat) (t : Tree) : ∀k∈(below cut t).inorder,k∈t.inorder := by
  induction t with
  | nil=>simp [below,Tree.inorder]
  | node k l r il ir=>
    by_cases low:k≤cut
    · simp only [below,low,↓reduceIte,Tree.inorder,List.mem_append,List.mem_cons]
      rintro a (h|rfl|h)
      · exact .inl (il _ h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (ir _ h))
    · simp [below,low,Tree.inorder]; exact fun a h=>.inl (il _ h)

private theorem above_mem (cut : Nat) (f : Nat→Nat) (t : Tree) :
    ∀k∈(aboveFlip cut f t).inorder,∃a∈t.inorder,k=f a := by
  induction t with
  | nil=>simp [aboveFlip,Tree.inorder]
  | node k l r il ir=>
    by_cases low:k≤cut
    · simp only [aboveFlip,low,↓reduceIte,Tree.inorder,List.mem_append,List.mem_cons]
      intro y h;obtain ⟨a,m,eq⟩:=ir _ h;exact ⟨a,.inr (.inr m),eq⟩
    · simp only [aboveFlip,low,↓reduceIte,Tree.inorder,List.mem_append,List.mem_cons]
      rintro a (h|rfl|h)
      · obtain ⟨y,m,e⟩:=ir _ h;exact ⟨y,.inr (.inr m),e⟩
      · exact ⟨k,.inr (.inl rfl),rfl⟩
      · obtain ⟨y,m,e⟩:=il _ h;exact ⟨y,.inl m,e⟩

private theorem upper_irrelevant {hi : Nat} (lo : Nat) (t : BinaryTree Nat)
    (small : ∀k∈t,k<hi) : clip lo hi t=clip lo (hi-1) t := by
  induction t with
  | nil => rfl
  | node k l r il ir =>
    have bk:=small _ .here
    have a:=il (fun w m=>small _ (BinaryTree.mem_node_iff.mpr (.inr (.inl m))))
    have b:=ir (fun w m=>small _ (BinaryTree.mem_node_iff.mpr (.inr (.inr m))))
    by_cases kl:k<lo <;> simp [clip,kl,show ¬hi<k by omega,show ¬hi-1<k by omega,a,b]

private theorem clip_empty_above (lo hi : Nat) (T : BinaryTree Nat) (law : ∀k∈T,hi<k) : clip lo hi T=.nil := by
  induction T with
  | nil => rfl
  | node k l r il ir =>
    have bound:=law _ .here
    have l':=il (fun k m=>law _ (BinaryTree.mem_node_iff.mpr (.inr (.inl m))))
    have r':=ir (fun k m=>law _ (BinaryTree.mem_node_iff.mpr (.inr (.inr m))))
    by_cases low:k<lo <;> simp [clip,low,bound,l',r']

theorem restore_left {x hi cut : Nat} (A B : BinaryTree Nat) (bst : (BinaryTree.node x A B).IsBST)
    (inr : x≤hi) (low : x≤cut) (f : Nat→Nat) :
    let fresh:=clip (x+1) hi (.node x A B)
    let whole:=clip x hi (.node x A B)
    ReadRow 4 (below cut fresh) (below cut whole) 0 ∧
      aboveFlip cut f whole=aboveFlip cut f fresh ∧
      rightDepth (below cut whole)=rightDepth (below cut fresh)+1 := by
  dsimp only
  have l:=clip_empty_below x hi A (fun k m=>BinaryTree.lt_of_IsBST_left _ _ _ bst m)
  have r:=clip_skip (hi:=hi) B (fun h=>(Nat.lt_irrefl x) (BinaryTree.gt_of_IsBST_right _ _ _ bst h))
  have form : clip x hi (.node x A B)=.node x .nil (clip (x+1) hi (.node x A B)) := by
    simp [clip,show ¬hi<x by omega,l,r]
  rw [form]
  simp only [below,aboveFlip,low,↓reduceIte,rightDepth,and_true]
  refine .push _ _ (fun k m=>?_)
  have :=(clip_range (x+1) hi (.node x A B) k (below_mem _ _ _ m)).1
  omega

theorem restore_right {x lo cut N : Nat} (A B : BinaryTree Nat) (bst : (BinaryTree.node x A B).IsBST)
    (inr : lo≤x) (positive : 0<x) (bound : x≤N) (high : cut<x) :
    let fresh:=clip lo (x-1) (.node x A B)
    let whole:=clip lo x (.node x A B)
    ReadRow 4 (aboveFlip cut (N-·) fresh) (aboveFlip cut (N-·) whole) 0 ∧
      below cut whole=below cut fresh ∧
      rightDepth (aboveFlip cut (N-·) whole)=rightDepth (aboveFlip cut (N-·) fresh)+1 := by
  dsimp only
  have r:=clip_empty_above lo x B (fun k m=>BinaryTree.gt_of_IsBST_right _ _ _ bst m)
  have l:=upper_irrelevant lo A (fun k m=>BinaryTree.lt_of_IsBST_left _ _ _ bst m)
  have form : clip lo x (.node x A B)=.node x (clip lo (x-1) (.node x A B)) .nil := by
    simp [clip,show ¬x<lo by omega,show x-1<x by omega,r,l]
  rw [form]
  simp only [below,aboveFlip,Nat.not_le.mpr high,↓reduceIte,rightDepth,and_true]
  refine .push _ _ (fun k m=>?_)
  obtain ⟨a,am,eq⟩:=above_mem cut (N-·) (clip lo (x-1) (.node x A B)) _ m
  have :=(clip_range lo (x-1) (.node x A B) a am).2
  omega

end DequeSplay.StaticPath
