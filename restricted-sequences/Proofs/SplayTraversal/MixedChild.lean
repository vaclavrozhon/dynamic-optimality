import SplayTraversal.MixedLedgerDefs
import SplayTraversal.MixedChildPairs
import SplayTraversal.MixedChildSpine

/-! Existing-child payment for independently oriented depth-first search.
Only the actual next date on the specified side is used. Any number of
queries on the opposite side can intervene. -/
namespace SplayTraversal.Physical.Mixed
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem side_count {n} (t : BinaryTree Nat) (w : Fin n→Nat) (bst : t.IsBST)
    (has : ∀i,w i∈t) {i j : Fin n} (ij : i<j) (d : Dir) (l h lj hj : Nat)
    (ks : List Nat) (b : BinaryTree Nat)
    (saved : WholeSubtree b (splay (state t w i) (w i))) (key : w j∈b)
    (idle : ∀a : Fin n,i<a → a<j → w a∉b) (chunk : ks <+: visited b (w j))
    (cover : ∀ y∈winners t w i d l h,y∈ks) (mark : Nat→Bool) (e : Dir)
    (flag : ∀y∈ks,mark y=true) (src : mark (w j)=false)
    (dir : ∀f∈(descend (state t w j) (w j)).2,mark f.key=true → f.dir=e)
    (out : ∀y,mark y=true → y<lj ∨ hj<y) :
    (winners t w i d l h).card ≤ 2*(exteriorLoss t w j lj hj).card+2 := by
  have real : WholeSubtree b (splaySeq t w i.succ) := by rwa [splaySeq_succ]
  have still := seq_frozen w bst has i.succ j.castSucc (show i.val+1 ≤ j.val from ij) real
    (fun a ia aj=>idle a ia aj)
  obtain ⟨lead,lead_eq⟩:=subtree_visit_suffix (w j) (seq_bst bst w j.castSucc) still key
  obtain ⟨tail,tail_eq⟩:=chunk
  have segment : ks <:+: path t w j := ⟨lead,tail,by
    change lead++ks++tail=visited (splaySeq t w j.castSucc) (w j)
    rw [←lead_eq,←tail_eq,List.append_assoc]⟩
  have bill:=block_loss (seq_bst bst w j.castSucc) (seq_member (has j) w j.castSucc)
    ks segment mark e dir src flag
  have small : (winners t w i d l h).card≤ks.length :=
    (Finset.card_le_card (fun y hy=>List.mem_toFinset.2 (cover y hy))).trans (List.toFinset_card_le _)
  let losses:=(loss t w j).filter mark
  have nodup : losses.Nodup := (Date.losses_nodup (seq_bst bst w j.castSucc)
    (seq_member (has j) w j.castSucc)).filter _
  have sub : losses.toFinset ⊆ exteriorLoss t w j lj hj := by
    intro y ym
    obtain ⟨inLoss,paid⟩:=List.mem_filter.1 (List.mem_toFinset.1 ym)
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 inLoss,out y paid⟩
  have budget:=Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nodup] at budget
  change ks.length≤2*losses.length+2 at bill
  omega

theorem nonempty_left {n} (t : BinaryTree Nat) (w : Fin n→Nat) (bst : t.IsBST)
    (has : ∀i,w i∈t) {i j : Fin n} (ij : i<j) (l h lj hj : Nat)
    (parent : l≤w i) (left : w j<w i) (floor : l≤w j)
    (idle : ∀a : Fin n,i<a → a<j → w i<w a) (shrink : l≤lj) :
    (winners t w i .L l h).card≤2*(exteriorLoss t w j lj hj).card+2 := by
  let T:=state t w i
  have good:=seq_bst bst w i.castSucc
  have resident:=seq_member (has i) w i.castSucc
  obtain ⟨L,R,shape⟩:=splay_root_of_contains' T (w i) good resident
  have afterGood:=IsBST_splay T (w i) good
  rw [shape] at afterGood
  have key0:=seq_member (has j) w i.succ
  rw [splaySeq_succ] at key0
  change w j∈splay T (w i) at key0
  rw [shape] at key0
  have key : w j∈L := by
    rcases mem_node_iff.1 key0 with eq|lower|above
    · omega
    · exact lower
    · have:=gt_of_IsBST_right _ _ _ afterGood above;omega
  let mark:=fun y : Nat=>decide (y<l)
  let ks:=(nearContour .R L).filter mark
  have pref : ks <+: nearContour .R L := filter_prefix _ mark
    ((right_increasing (IsBST_left_of_IsBST afterGood)).imp (fun {a b} ab h=>by
      change decide (b<l)=true at h
      exact decide_eq_true (ab.trans (of_decide_eq_true h))))
  have flags (z) (zm : z∈ks) : mark z=true := (List.mem_filter.1 zm).2
  apply side_count t w bst has ij .L l h lj hj ks L (shape ▸ WholeSubtree.left .root) key
    (fun a ia aj inside=>Nat.lt_asymm (idle a ia aj) (lt_of_IsBST_left _ _ _ afterGood inside))
    (prefix_visit _ _ pref (fun z m=>(of_decide_eq_true (flags z m)).trans_le floor))
    (mark:=mark) (e:=.R) (flag:=flags)
  · intro y ym
    obtain ⟨seen,outside,alive⟩:=Finset.mem_filter.1 ym
    change y<l at outside
    have small:=outside.trans_le parent
    obtain low|high:=won_contour good resident shape (List.mem_toFinset.1 seen) small.ne alive
    · exact List.mem_filter.2 ⟨low,decide_eq_true outside⟩
    · have:=gt_of_IsBST_right _ _ _ afterGood (contour_keys .L R _ high);omega
  · exact decide_eq_false (Nat.not_lt.mpr floor)
  · intro f fm fm'
    exact lower_is_right (w j) _ fm ((of_decide_eq_true fm').trans_le floor)
  · intro y ym; exact .inl ((of_decide_eq_true ym).trans_le shrink)

theorem nonempty_right {n} (t : BinaryTree Nat) (w : Fin n→Nat) (bst : t.IsBST)
    (has : ∀i,w i∈t) {i j : Fin n} (ij : i<j) (l h lj hj : Nat)
    (parent : w i≤h) (right : w i<w j) (ceiling : w j≤h)
    (idle : ∀a : Fin n,i<a → a<j → w a<w i) (shrink : hj≤h) :
    (winners t w i .R l h).card≤2*(exteriorLoss t w j lj hj).card+2 := by
  let T:=state t w i
  have good:=seq_bst bst w i.castSucc
  have resident:=seq_member (has i) w i.castSucc
  obtain ⟨L,R,shape⟩:=splay_root_of_contains' T (w i) good resident
  have afterGood:=IsBST_splay T (w i) good
  rw [shape] at afterGood
  have key0:=seq_member (has j) w i.succ
  rw [splaySeq_succ] at key0
  change w j∈splay T (w i) at key0
  rw [shape] at key0
  have key : w j∈R := by
    rcases mem_node_iff.1 key0 with eq|lower|above
    · omega
    · have:=lt_of_IsBST_left _ _ _ afterGood lower;omega
    · exact above
  let mark:=fun y : Nat=>decide (h<y)
  let ks:=(nearContour .L R).filter mark
  have pref : ks <+: nearContour .L R := filter_prefix _ mark
    ((left_decreasing R (IsBST_right_of_IsBST afterGood)).imp (fun {a b} ab hb=>by
      change decide (h<b)=true at hb
      exact decide_eq_true ((of_decide_eq_true hb).trans ab)))
  have flags (z) (zm : z∈ks) : mark z=true := (List.mem_filter.1 zm).2
  apply side_count t w bst has ij .R l h lj hj ks R (shape ▸ WholeSubtree.right .root) key
    (fun a ia aj inside=>Nat.lt_asymm (idle a ia aj) (gt_of_IsBST_right _ _ _ afterGood inside))
    (above_prefix_visit _ _ _ pref (fun z m=>ceiling.trans_lt (of_decide_eq_true (flags z m))))
    (mark:=mark) (e:=.L) (flag:=flags)
  · intro y ym
    obtain ⟨seen,outside,alive⟩:=Finset.mem_filter.1 ym
    change h<y at outside
    have high:=parent.trans_lt outside
    obtain low|upper:=won_contour good resident shape (List.mem_toFinset.1 seen) high.ne' alive
    · have:=lt_of_IsBST_left _ _ _ afterGood (contour_keys .R L _ low);omega
    · exact List.mem_filter.2 ⟨upper,decide_eq_true outside⟩
  · exact decide_eq_false (Nat.not_lt.mpr ceiling)
  · intro f fm fm'
    exact upper_is_left (w j) _ fm (ceiling.trans_lt (of_decide_eq_true fm'))
  · intro y ym; exact .inr (shrink.trans_lt (of_decide_eq_true ym))

theorem nonempty_child {n} (t : BinaryTree Nat) (w : Fin n→Nat) (bst : t.IsBST)
    (has : ∀i,w i∈t) (C : Calendar t w) {d i j} (child : C.child d i=some j) :
    (winners t w i d (C.lo i) (C.hi i)).card≤2*(exteriorLoss t w j (C.lo j) (C.hi j)).card+2 := by
  cases d with
  | L =>
    obtain ⟨ij,floor,side,idle,shrink,_⟩:=C.left_present i j child
    exact nonempty_left t w bst has ij _ _ _ _ (C.bounds i).1 side floor idle shrink
  | R =>
    obtain ⟨ij,side,ceil,idle,_,shrink⟩:=C.right_present i j child
    exact nonempty_right t w bst has ij _ _ _ _ (C.bounds i).2 side ceil idle shrink

end
end SplayTraversal.Physical.Mixed
#print axioms SplayTraversal.Physical.Mixed.nonempty_child
