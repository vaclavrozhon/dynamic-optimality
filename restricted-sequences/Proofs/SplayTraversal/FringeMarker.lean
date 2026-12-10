import SplayTraversal.FringeBills
import SplayTraversal.PastUpper

/-! An actual global contour winner leaves a literal rooted subtree containing
every key between the winner and the pivot. Its protection survives until the
next physical visit, with either choice of subsequent search directions. -/
namespace SplayTraversal.Fringe
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical

def between (x y a : Nat) := (x<a ∧ a<y) ∨ (y<a ∧ a<x)

structure Covered (T : BinaryTree Nat) (y x : Nat) where
  l : BinaryTree Nat
  r : BinaryTree Nat
  whole : WholeSubtree (.node y l r) T
  covers : ∀a∈T,between y x a → a∈(.node y l r : BinaryTree Nat)

private theorem side_covers (d : Dir) (T : BinaryTree Nat) (bst : T.IsBST)
    (y : Nat) (spine : y∈nearContour d T) :
    ∃l r, WholeSubtree (.node y l r) T ∧ ∀a∈T,(if d=.R then y≤a else a≤y) →
      a∈(.node y l r : BinaryTree Nat) := by
  induction T with
  | nil => simp [nearContour] at spine
  | node k u v iu iv =>
    cases d with
    | R =>
      rcases List.mem_cons.mp spine with rfl|tail
      · exact ⟨u,v,.root,fun _ m _=>m⟩
      · obtain ⟨l,r,sub,all⟩:=iv (IsBST_right_of_IsBST bst) tail
        have yz:y∈v := sub.key_mem Mem.here
        have ky:=gt_of_IsBST_right _ _ _ bst yz
        refine ⟨l,r,.right sub,?_⟩
        intro a ha order
        simp at order
        rcases mem_node_iff.mp ha with eq|low|high
        · omega
        · have :=lt_of_IsBST_left _ _ _ bst low
          omega
        · exact all _ high order
    | L =>
      rcases List.mem_cons.mp spine with rfl|tail
      · exact ⟨u,v,.root,fun _ m _=>m⟩
      · obtain ⟨l,r,sub,all⟩:=iu (IsBST_left_of_IsBST bst) tail
        have yz:y∈u := sub.key_mem Mem.here
        have yk:=lt_of_IsBST_left _ _ _ bst yz
        refine ⟨l,r,.left sub,?_⟩
        intro a ha order
        simp at order
        rcases mem_node_iff.mp ha with eq|low|high
        · omega
        · exact all _ low order
        · have :=gt_of_IsBST_right _ _ _ bst high
          omega

theorem right_marker {w y : Nat} {l r : BinaryTree Nat}
    (bst : (BinaryTree.node w l r).IsBST) (spine : y∈nearContour .R l) :
    Nonempty (Covered (.node w l r) y w) := by
  obtain ⟨a,b,sub,all⟩:=side_covers .R l (IsBST_left_of_IsBST bst) y spine
  have yw:=lt_of_IsBST_left _ _ _ bst (sub.key_mem Mem.here)
  refine ⟨⟨a,b,.left sub,?_⟩⟩
  intro k m hk
  unfold between at hk
  rcases mem_node_iff.mp m with eq|lo|hi
  · omega
  · exact all _ lo (by simp; omega)
  · have :=gt_of_IsBST_right _ _ _ bst hi
    omega

theorem left_marker {w y : Nat} {l r : BinaryTree Nat}
    (bst : (BinaryTree.node w l r).IsBST) (spine : y∈nearContour .L r) :
    Nonempty (Covered (.node w l r) y w) := by
  obtain ⟨a,b,sub,all⟩:=side_covers .L r (IsBST_right_of_IsBST bst) y spine
  have wy:=gt_of_IsBST_right _ _ _ bst (sub.key_mem Mem.here)
  refine ⟨⟨a,b,.right sub,?_⟩⟩
  intro k m hk
  unfold between at hk
  rcases mem_node_iff.mp m with eq|lo|hi
  · omega
  · have :=lt_of_IsBST_left _ _ _ bst lo
    omega
  · exact all _ hi (by simp; omega)

/-- Both same-side pair winners and opposite-side single winners are genuine
members of the after-tree contour at the source, even with intervening past frames. -/
theorem fresh_cover {T : BinaryTree Nat} {x y : Nat} (bst : T.IsBST) (has : x∈T) (d : Dir)
    (winner : y∈((groups d (descend T x).2).map Group.winner)) :
    Nonempty (Covered (splay T x) y x) := by
  obtain ⟨l,r,_,shape⟩:=ordinary_groups T x bst has
  have ord:=IsBST_splay T x bst
  rw [shape] at ord ⊢
  cases d with
  | L =>
    apply left_marker ord
    rw [assemble,contour_fold]
    exact List.mem_append_left _ (List.mem_reverse.mpr winner)
  | R =>
    apply right_marker ord
    rw [assemble,contour_fold]
    exact List.mem_append_left _ (List.mem_reverse.mpr winner)

theorem preserve_cover {m y x : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (a b : Fin (m+1)) (leTime : a ≤ b)
    (c : Covered (splaySeq T w a) y x)
    (untouched : ∀j : Fin m,a.val ≤ j.val → j.val < b.val →
      y∉visited (splaySeq T w j.castSucc) (w j)) :
    Nonempty (Covered (splaySeq T w b) y x) := by
  have steady : ∀j : Fin m,a.val ≤ j.val → j.val < b.val → w j∉(.node y c.l c.r : BinaryTree Nat) := by
    intro j aj jb hit
    let d:=Finset.univ.filter (fun i : Fin m=>a.val ≤ i.val ∧ i.val ≤ j.val ∧ w i∈(.node y c.l c.r : BinaryTree Nat))
    have jd : j∈d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,aj,Nat.le_refl _,hit⟩
    let f:=d.min' ⟨_,jd⟩
    have fm:=Finset.min'_mem d ⟨_,jd⟩
    change f∈d at fm
    obtain ⟨af,fj,inside⟩:= (Finset.mem_filter.mp fm).2
    have still:=seq_frozen w bst has a f.castSucc af c.whole (by
      intro i ai early inside'
      change i.val < f.val at early
      have im:i∈d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ai,early.le.trans fj,inside'⟩
      have first:=Finset.min'_le d i im
      change f.val ≤ i.val at first
      omega)
    exact untouched f af (lt_of_le_of_lt fj jb) ((hit_root_iff (seq_bst bst _ _) (seq_member (has f) _ _) still).2 inside)
  have sub:=seq_frozen w bst has a b leTime c.whole steady
  refine ⟨⟨c.l,c.r,sub,?_⟩⟩
  intro v mem bet
  apply c.covers v _ bet
  rw [mem_iff_mem_toKeyList,seq_keys]
  rwa [mem_iff_mem_toKeyList,seq_keys] at mem

#print axioms fresh_cover
#print axioms preserve_cover
end SplayTraversal.Fringe
