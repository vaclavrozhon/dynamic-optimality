import SplayTraversal.DateMacro

/-! The genuine reassembled path in the ordinary Splay tree has precisely
one new priority, while every hanging child retains its old contents and
all its old priorities. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary

private theorem below_reassemble (t : BinaryTree Nat) (fs : List (Frame Nat)) :
    WholeSubtree t (reassemble t fs) := by
  induction fs generalizing t with
  | nil => exact .root
  | cons f fs ih =>
    rcases f with ⟨d,k,v⟩
    apply nested_subtree _ (ih _)
    cases d
    · exact .left .root
    · exact .right .root

private theorem sibling_origin (fs : List (Frame Nat)) (t : BinaryTree Nat) {x : Nat}
    (has : x∈t) (bst : (reassemble t fs).IsBST) :
    ∀f∈fs,WholeSubtree f.sibling (reassemble t fs) ∧ x∉f.sibling := by
  induction fs generalizing t with
  | nil => simp
  | cons f fs ih =>
    rcases f with ⟨d,k,v⟩
    have upper:=below_reassemble ((⟨d,k,v⟩ : Frame Nat).attach t) fs
    have localbst:=subtree_bst bst upper
    have inner : x∈(⟨d,k,v⟩ : Frame Nat).attach t := by
      cases d
      · exact .left has
      · exact .right has
    intro g gm
    rcases List.mem_cons.1 gm with rfl|later
    · cases d with
      | L =>
        refine ⟨nested_subtree (.right .root) upper,?_⟩
        exact fun e=>lt_asymm (lt_of_IsBST_left _ _ _ localbst has)
          (gt_of_IsBST_right _ _ _ localbst e)
      | R =>
        refine ⟨nested_subtree (.left .root) upper,?_⟩
        exact fun e=>lt_asymm (lt_of_IsBST_left _ _ _ localbst e)
          (gt_of_IsBST_right _ _ _ localbst has)
    · exact ih _ inner bst g later

structure FrameOK (h : Height) (v : Int) (f : Frame Nat) : Prop where
  top : h f.key=v
  off : Payload h v f.sibling

theorem group_inputs {h v} (d : Dir) (fs : List (Frame Nat)) (good : ∀f∈fs,FrameOK h v f) :
    ∀g∈groups d fs,GroupOK h v g := by
  induction fs using List.twoStepInduction with
  | nil => simp [groups]
  | singleton f =>
    have fg:=good f (.head _)
    cases d <;> rcases f with ⟨d',k,t⟩ <;> cases d' <;>
      simp [groups,markSingle,GroupOK] <;> exact ⟨fg.top,fg.off⟩
  | cons_cons f g fs ih =>
    have fg:=good f (.head _)
    have gg:=good g (.tail _ (.head _))
    have tail:=ih (fun h m=>good h (.tail _ (.tail _ m)))
    intro q qm
    rcases List.mem_append.1 qm with first|later
    · cases d <;> rcases f with ⟨d',k,t⟩ <;> cases d' <;>
        rcases g with ⟨e,j,u⟩ <;> cases e <;>
        simp [markPair,markSingle] at first <;> subst q <;>
        first | exact ⟨fg.top,gg.top,fg.off,gg.off⟩ | exact ⟨fg.top,fg.off⟩ | exact ⟨gg.top,gg.off⟩
    · exact tail q later

structure After (h : Height) (v : Int) (T : BinaryTree Nat) (x : Nat) where
  left : BinaryTree Nat
  right : BinaryTree Nat
  center : (descend T x).1=.node x left right
  shape : splay T x=.node x (assemble .R left (descend T x).2)
    (assemble .L right (descend T x).2)
  source : paint h v T x x=v
  baseL : Payload (paint h v T x) v left
  baseR : Payload (paint h v T x) v right
  frame : ∀f∈(descend T x).2,FrameOK (paint h v T x) v f

theorem after {h T v x} (bst : T.IsBST) (xt : x∈T) (fresh : Cold h v T) (ok : Valid h T) :
    Nonempty (After h v T x) := by
  obtain ⟨l,r,loc,shape⟩:=ordinary_groups T x bst xt
  have row:=visited_native bst xt
  have re:=descend_preserves_tree T x
  rw [loc] at re
  have sub : WholeSubtree (.node x l r) T:=re ▸ below_reassemble _ _
  have inner:=subtree_bst bst sub
  have safe {A : BinaryTree Nat} (here : WholeSubtree A T) (miss : x∉A) :
      Payload (paint h v T x) v A := by
    have eq : ∀z∈A,h z=paint h v T x z := fun z zm=>by simp [paint,missed_keys bst xt here miss zm]
    exact ⟨cold_congr eq (fun z zm=>fresh z (here.key_mem zm)),valid_congr (valid_whole ok here) eq⟩
  refine ⟨⟨l,r,loc,shape,?_,?_,?_,?_⟩⟩
  · simp [paint,row]
  · exact safe (nested_subtree (.left .root) sub) (fun m=>(lt_irrefl x) (lt_of_IsBST_left _ _ _ inner m))
  · exact safe (nested_subtree (.right .root) sub) (fun m=>(lt_irrefl x) (gt_of_IsBST_right _ _ _ inner m))
  · intro f fmem
    have seen : f.key∈visited T x := by rw [row];exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem fmem))
    have assembled : (reassemble (.node x l r) (descend T x).2).IsBST := by rw [re];exact bst
    obtain ⟨shell,miss⟩:=sibling_origin (descend T x).2 (.node x l r) Mem.here assembled f fmem
    refine ⟨by simp [paint,seen],safe (re ▸ shell) miss⟩

theorem row_valid {h T v x} (bst : T.IsBST) (xt : x∈T) (fresh : Cold h v T) (ok : Valid h T) :
    Valid (paint h v T x) (splay T x) := by
  obtain ⟨a⟩:=after bst xt fresh ok
  have l:=fold_valid .R _ a.left ⟨.cold a.baseL.1,a.baseL.2⟩ (group_inputs .R _ a.frame)
  have r:=fold_valid .L _ a.right ⟨.cold a.baseR.1,a.baseR.2⟩ (group_inputs .L _ a.frame)
  rw [a.shape]
  exact ⟨⟨.R,by simpa only [a.source,assemble] using l.1⟩,⟨.L,by simpa only [a.source,assemble] using r.1⟩,l.2,r.2⟩

#print axioms row_valid
end SplayTraversal.Physical.Date
