import SplayLaminar.RetainedFrontier
import SplayLaminar.RetainedColorInterval

/-! The usual rank color of an upper BST piece identifies exactly the
retained singletons and the individual hanging subtrees. -/
namespace SplayLaminar.Preorder.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
noncomputable section

theorem own_color {C : Tree} {x y : Nat} (xm : x ∈ keys C) :
    color (keys C) x = color (keys C) y ↔ x = y := by
  constructor
  · intro same
    rcases lt_trichotomy x y with lt|eq|gt
    · exact ((color_strict lt (.inl xm)).ne same).elim
    · exact eq
    · exact ((color_strict gt (.inr xm)).ne same.symm).elim
  · rintro rfl
    rfl

private theorem child_color {T C J D : Tree} (bst : T.IsBST) (top : Top C T)
    (sub : WholeSubtree J T) (eq : keys C ∩ keys J = keys D) {x y : Nat}
    (hx : x ∈ J) (hy : y ∈ J) :
    color (keys C) x = color (keys C) y ↔ color (keys D) x = color (keys D) y := by
  have convex : Execution.MarkConvex (keys C) (keys J) := by
    intro a ha b hb v hv av vb
    exact keys_mem.2 (whole_convex bst sub (keys_mem.1 ha) (keys_mem.1 hb)
      (top.retains (keys_mem.1 hv)) av vb)
  simpa [eq] using Execution.interval_color_eq convex (keys_mem.2 hx) (keys_mem.2 hy)

private theorem left_keys {p : Nat} {a b l r : Tree} (bst : (.node p l r : Tree).IsBST)
    (ltop : Top a l) (rtop : Top b r) :
    keys (.node p a b) ∩ keys l = keys a := by
  ext k
  simp only [mem_inter,keys_mem]
  constructor
  · rintro ⟨hk,hl⟩
    have below := lt_of_IsBST_left _ _ _ bst hl
    rcases mem_node_iff.mp hk with he|ha|hb
    · omega
    · exact ha
    · exact (lt_asymm below (gt_of_IsBST_right _ _ _ bst (rtop.retains hb))).elim
  · intro ha
    exact ⟨.left ha,ltop.retains ha⟩

private theorem right_keys {p : Nat} {a b l r : Tree} (bst : (.node p l r : Tree).IsBST)
    (ltop : Top a l) (rtop : Top b r) :
    keys (.node p a b) ∩ keys r = keys b := by
  ext k
  simp only [mem_inter,keys_mem]
  constructor
  · rintro ⟨hk,hr⟩
    have above := gt_of_IsBST_right _ _ _ bst hr
    rcases mem_node_iff.mp hk with he|ha|hb
    · omega
    · exact (lt_asymm above (lt_of_IsBST_left _ _ _ bst (ltop.retains ha))).elim
    · exact hb
  · intro hb
    exact ⟨.right hb,rtop.retains hb⟩

theorem block_color_iff {T C : Tree} (bst : T.IsBST) (top : Top C T)
    {G F : Tree × Tree} (gm : G ∈ blocks T T C) (fm : F ∈ blocks T T C)
    {y z : Nat} (yg : y ∈ G.1) (zf : z ∈ F.1) :
    color (keys C) y = color (keys C) z ↔ G = F := by
  induction top generalizing G F y z with
  | empty T =>
    cases T with
    | nil => simp [blocks] at gm
    | node k l r =>
      simp only [blocks,List.mem_singleton] at gm fm
      subst G
      subst F
      simp [color,prior,keys,BinaryTree.toKeyList]
  | @grow p a b l r lt rt il ir =>
    let leftBST := IsBST_left_of_IsBST bst
    let rightBST := IsBST_right_of_IsBST bst
    have lhit {D : Tree × Tree} (hd : D ∈ blocks l l a) {x : Nat} (hx : x ∈ D.1) :
        x ∈ l := (block_spec (Top.self l) lt leftBST hd).1.key_mem hx
    have rhit {D : Tree × Tree} (hd : D ∈ blocks r r b) {x : Nat} (hx : x ∈ D.1) :
        x ∈ r := (block_spec (Top.self r) rt rightBST hd).1.key_mem hx
    have cross {E D : Tree × Tree} {x v : Nat} (em : E ∈ blocks l l a)
        (dm : D ∈ blocks r r b) (xe : x ∈ E.1) (vd : v ∈ D.1) :
        color (keys (.node p a b)) x ≠ color (keys (.node p a b)) v ∧ E ≠ D := by
      have xp := lt_of_IsBST_left _ _ _ bst (lhit em xe)
      have pv := gt_of_IsBST_right _ _ _ bst (rhit dm vd)
      have root : p ∈ keys (.node p a b) := keys_mem.2 .here
      refine ⟨((color_strict xp (.inr root)).trans (color_strict pv (.inl root))).ne,?_⟩
      rintro rfl
      exact lt_asymm xp (gt_of_IsBST_right _ _ _ bst (rhit dm xe))
    rcases List.mem_append.mp gm with gl|gr <;> rcases List.mem_append.mp fm with fl|fr
    · exact (child_color bst (Top.grow lt rt) (.left .root) (left_keys bst lt rt)
        (lhit gl yg) (lhit fl zf)).trans (il leftBST gl fl yg zf)
    · have h := cross gl fr yg zf
      exact iff_of_false h.1 h.2
    · have h := cross fl gr zf yg
      exact iff_of_false (Ne.symm h.1) (Ne.symm h.2)
    · exact (child_color bst (Top.grow lt rt) (.right .root) (right_keys bst lt rt)
        (rhit gr yg) (rhit fr zf)).trans (ir rightBST gr fr yg zf)

theorem key_or_block {T C : Tree} (top : Top C T) {x : Nat} (hx : x ∈ T) :
    x ∈ keys C ∨ ∃ B ∈ blocks T T C, x ∈ B.1 := by
  induction top with
  | empty T =>
    cases T with
    | nil => exact (not_mem_nil _ hx).elim
    | node p l r => exact .inr ⟨_,List.mem_singleton_self _,hx⟩
  | grow lt rt il ir =>
    rcases mem_node_iff.mp hx with eq|hl|hr
    · subst x
      exact .inl (keys_mem.2 .here)
    · rcases il hl with own|⟨B,hm,inside⟩
      · exact .inl (keys_mem.2 (.left (keys_mem.1 own)))
      · exact .inr ⟨B,List.mem_append_left _ hm,inside⟩
    · rcases ir hr with own|⟨B,hm,inside⟩
      · exact .inl (keys_mem.2 (.right (keys_mem.1 own)))
      · exact .inr ⟨B,List.mem_append_right _ hm,inside⟩

end
end SplayLaminar.Preorder.Retained
