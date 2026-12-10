import Splay.PathFrameGroups
import Splay.RelaxedNear

/-! Every record and direction in the compacted rotation model is extracted from an
actual successful search in an ordinary BST. -/
namespace DequeSplay.StaticPath
open SplayTree

structure Facts (x : Nat) (T : BinaryTree Nat) (fs : List (Frame Nat)) : Prop where
  dirs : ∀ f∈fs, Direction x f
  increasing : fs.Pairwise LeftOrder
  keys : ∀ f∈fs, f.key∈T
  unique : (fs.map Frame.key).Nodup
  offpath : ∀ f∈fs, x∉f.sibling

theorem search_facts (x : Nat) (T : BinaryTree Nat) (bst : T.IsBST) :
    Facts x T (descend T x).2 := by
  induction T with
  | nil => simp [descend,descend.go]; constructor <;> simp
  | node k l r il ir =>
    rcases Nat.lt_trichotomy x k with lt|eq|gt
    · rw [descend_node_lt lt]
      let I:=il (BinaryTree.IsBST_left_of_IsBST bst)
      have small : ∀f∈(descend l x).2,f.key<k := fun f m=>BinaryTree.lt_of_IsBST_left _ _ _ bst (I.keys f m)
      constructor
      · intro f m
        rcases List.mem_append.mp m with fm|fm
        · exact I.dirs _ fm
        · obtain rfl : f=⟨.L,k,r⟩ := List.mem_singleton.mp fm
          exact ⟨fun _=>lt,by simp⟩
      · apply List.pairwise_append.mpr
        exact ⟨I.increasing,by simp,by intro a am b bm; obtain rfl :=List.mem_singleton.mp bm; exact fun _ _=>small a am⟩
      · intro f m
        rcases List.mem_append.mp m with fm|fm
        · exact BinaryTree.mem_node_iff.mpr (.inr (.inl (I.keys _ fm)))
        · obtain rfl :=List.mem_singleton.mp fm;exact .here
      · simp only [List.map_append,List.map_cons,List.map_nil]
        apply List.pairwise_append.mpr
        refine ⟨I.unique,by simp,?_⟩
        intro a am b bm
        obtain ⟨f,fm,rfl⟩:=List.mem_map.mp am
        obtain rfl :=List.mem_singleton.mp bm
        exact Nat.ne_of_lt (small _ fm)
      · intro f m
        rcases List.mem_append.mp m with fm|fm
        · exact I.offpath _ fm
        · obtain rfl :=List.mem_singleton.mp fm
          intro m;have :=BinaryTree.gt_of_IsBST_right l k r bst m;omega
    · subst k;rw [descend_node_eq];constructor <;> simp
    · rw [descend_node_gt gt]
      let I:=ir (BinaryTree.IsBST_right_of_IsBST bst)
      have large : ∀f∈(descend r x).2,k<f.key := fun f m=>BinaryTree.gt_of_IsBST_right _ _ _ bst (I.keys f m)
      constructor
      · intro f m
        rcases List.mem_append.mp m with fm|fm
        · exact I.dirs _ fm
        · obtain rfl :=List.mem_singleton.mp fm
          exact ⟨by simp,fun _=>gt⟩
      · apply List.pairwise_append.mpr
        refine ⟨I.increasing,by simp,?_⟩
        intro a am b bm; obtain rfl :=List.mem_singleton.mp bm
        simp [LeftOrder]
      · intro f m
        rcases List.mem_append.mp m with fm|fm
        · exact BinaryTree.mem_node_iff.mpr (.inr (.inr (I.keys _ fm)))
        · obtain rfl :=List.mem_singleton.mp fm;exact .here
      · simp only [List.map_append,List.map_cons,List.map_nil]
        apply List.pairwise_append.mpr
        refine ⟨I.unique,by simp,?_⟩
        intro a am b bm
        obtain ⟨f,fm,rfl⟩:=List.mem_map.mp am
        obtain rfl :=List.mem_singleton.mp bm
        exact Nat.ne_of_gt (large _ fm)
      · intro f m
        rcases List.mem_append.mp m with fm|fm
        · exact I.offpath _ fm
        · obtain rfl :=List.mem_singleton.mp fm
          intro m;have :=BinaryTree.lt_of_IsBST_left l k r bst m;omega

theorem clip_skip {x hi : Nat} (T : BinaryTree Nat) (skip : x∉T) :
    clip x hi T=clip (x+1) hi T := by
  induction T with
  | nil => rfl
  | node k l r il ir =>
    have neq : k≠x := fun e=>skip (e ▸ BinaryTree.Mem.here)
    have L : x∉l := fun h=>skip (BinaryTree.mem_node_iff.mpr (.inr (.inl h)))
    have R : x∉r := fun h=>skip (BinaryTree.mem_node_iff.mpr (.inr (.inr h)))
    by_cases low : k<x
    · simp [clip,low,show k<x+1 by omega,ir R]
    · simp [clip,low,show ¬k<x+1 by omega,il L,ir R]

theorem clip_empty_below (x hi : Nat) (T : BinaryTree Nat) (all : ∀k∈T,k<x) : clip x hi T=.nil := by
  induction T with
  | nil => rfl
  | node k l r il ir =>
    have low : k<x := all _ .here
    simpa [clip,low] using ir (fun y m=>all y (BinaryTree.mem_node_iff.mpr (.inr (.inr m))))

end DequeSplay.StaticPath
