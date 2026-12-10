import SplayLaminar.Fresh
import Geometry.MixedDFSNames

/-! A depth-first schedule that retains the actual ordered search tree in each request.
A node's flag chooses the order of its two complete child blocks. -/
namespace SplayLaminar.Mixed
open SplayTree BinaryTree SplayOrdinary SplayLaminar.Preorder SplayTraversal.Physical

def requests (rightFirst : Nat→Bool) : BinaryTree Nat → List Request
  | .nil => []
  | .node k l r => ⟨k,l,r⟩ :: (if rightFirst k then requests rightFirst r ++ requests rightFirst l
      else requests rightFirst l ++ requests rightFirst r)

theorem same_requests (Q : BinaryTree Nat) (f : Nat→Bool) :
    (requests f Q).Perm (Preorder.requests Q) := by
  induction Q with
  | nil => exact .nil
  | node k l r il ir =>
    cases h:f k
    · exact .cons _ (by simpa only [requests,h,Bool.false_eq_true,ite_false] using il.append ir)
    · apply List.Perm.cons
      simpa only [h,ite_true] using (ir.append il).trans List.perm_append_comm

theorem keys (Q : BinaryTree Nat) (f : Nat→Bool) :
    (requests f Q).map Request.key=DequeSplit.Mixed.oriented Q f := by
  induction Q with
  | nil => rfl
  | node k l r il ir => cases h:f k <;> simp [requests,DequeSplit.Mixed.oriented,h,il,ir]

theorem in_tree {q : Request} {Q : BinaryTree Nat} {f : Nat→Bool} (m:q∈requests f Q) :
    q.key∈Q := Preorder.request_in ((same_requests Q f).mem_iff.mp m)

private theorem different {A B : BinaryTree Nat} {f : Nat→Bool}
    (dis : ∀x,x∈A→x∈B→False) {a b : Request} (am:a∈requests f A) (bm:b∈requests f B) :
    Follows a b := by
  have ta:=request_branch ((same_requests A f).mem_iff.mp am)
  have tb:=request_branch ((same_requests B f).mem_iff.mp bm)
  exact ⟨fun h=>dis a.key (in_tree am) (tb.key_mem h),
    fun x ha hb=>(dis x (ta.key_mem ha) (tb.key_mem hb)).elim⟩

theorem schedule_order (Q : BinaryTree Nat) (f : Nat→Bool) (bst : Q.IsBST) :
    (requests f Q).Pairwise Follows := by
  induction Q with
  | nil => exact .nil
  | node k l r il ir =>
    have left:=il (IsBST_left_of_IsBST bst)
    have right:=ir (IsBST_right_of_IsBST bst)
    have dis (x) (xl:x∈l) (xr:x∈r) := (lt_of_IsBST_left _ _ _ bst xl).asymm (gt_of_IsBST_right _ _ _ bst xr)
    have rootL (b) (m:b∈requests f l) : Follows ⟨k,l,r⟩ b := by
      have t:=request_branch ((same_requests l f).mem_iff.mp m)
      exact ⟨fun h=>(lt_irrefl k) (lt_of_IsBST_left _ _ _ bst (t.key_mem h)),fun _ _ _=>.left t⟩
    have rootR (b) (m:b∈requests f r) : Follows ⟨k,l,r⟩ b := by
      have t:=request_branch ((same_requests r f).mem_iff.mp m)
      exact ⟨fun h=>(lt_irrefl k) (gt_of_IsBST_right _ _ _ bst (t.key_mem h)),fun _ _ _=>.right t⟩
    cases h:f k <;> simp only [requests,h,Bool.false_eq_true,ite_false,ite_true,List.pairwise_cons,List.pairwise_append]
    · exact ⟨fun b m=>(List.mem_append.mp m).elim (rootL b) (rootR b),left,right,
        fun _ am _ bm=>different dis am bm⟩
    · exact ⟨fun b m=>(List.mem_append.mp m).elim (rootR b) (rootL b),right,left,
        fun _ am _ bm=>different (fun x xr xl=>dis x xl xr) am bm⟩

theorem subtree_slice {Q T : BinaryTree Nat} (f : Nat→Bool) (sub : WholeSubtree Q T) :
    ∃ L R:List Request, requests f T=L++(requests f Q++R) := by
  induction sub with
  | root => exact ⟨[],[],by simp⟩
  | @left k l r _ ih =>
    obtain ⟨L,R,e⟩:=ih
    cases h:f k
    · exact ⟨⟨k,l,r⟩::L,R++requests f r,by simp [requests,h,e,List.append_assoc]⟩
    · exact ⟨⟨k,l,r⟩::(requests f r++L),R,by simp [requests,h,e,List.append_assoc]⟩
  | @right k l r _ ih =>
    obtain ⟨L,R,e⟩:=ih
    cases h:f k
    · exact ⟨⟨k,l,r⟩::(requests f l++L),R,by simp [requests,h,e,List.append_assoc]⟩
    · exact ⟨⟨k,l,r⟩::L,R++requests f l,by simp [requests,h,e,List.append_assoc]⟩

/-- The first traversed child cannot hit physical keys in the pending opposite daughter.
The actual state passed to the second block is the result of running the first block. -/
theorem schedule_future (Q T : BinaryTree Nat) (f : Nat→Bool) (qb : Q.IsBST) (tb : T.IsBST)
    (contains : ∀x∈Q,x∈T) : (trace T (requests f Q)).Pairwise AncestorHit := by
  induction Q generalizing T with
  | nil => exact .nil
  | node k l r il ir =>
    let v:=splay T k
    have key:k∈T:=contains _ Mem.here
    have vb:v.IsBST:=IsBST_splay _ _ tb
    have lc (x) (hx:x∈l) : x∈v := (key_splay T k x).mpr (contains _ (.left hx))
    have rc (x) (hx:x∈r) : x∈v := (key_splay T k x).mpr (contains _ (.right hx))
    obtain ⟨A,B,top⟩:=splay_root_of_contains' T k tb key
    change v=.node k A B at top
    have ab:=top ▸ vb
    have low (x) (hx:x∈l) : x∈A := by
      have m:=lc x hx; rw [top] at m
      have lt:=lt_of_IsBST_left _ _ _ qb hx
      rcases mem_node_iff.mp m with eq|xl|xr
      · omega
      · exact xl
      · have := gt_of_IsBST_right _ _ _ ab xr;omega
    have high (x) (hx:x∈r) : x∈B := by
      have m:=rc x hx;rw [top] at m
      have gt:=gt_of_IsBST_right _ _ _ qb hx
      rcases mem_node_iff.mp m with eq|xl|xr
      · omega
      · have := lt_of_IsBST_left _ _ _ ab xl;omega
      · exact xr
    have common (U:BinaryTree Nat) (side:∀x∈U,x∈(.node k l r : BinaryTree Nat))
        (S : BinaryTree Nat) (e:Event) (em:e∈trace S (requests f U)) :
        AncestorHit ⟨⟨k,l,r⟩,T⟩ e := fun _=>side _ (in_tree (entry_in em))
    cases h:f k <;> simp only [requests,h,Bool.false_eq_true,ite_false,ite_true,trace,trace_append,
      List.pairwise_cons,List.pairwise_append]
    · refine ⟨fun e em=>(List.mem_append.mp em).elim (common l (fun _ m=>.left m) _ e)
          (common r (fun _ m=>.right m) _ e),
        il v (IsBST_left_of_IsBST qb) vb lc,
        ir _ (IsBST_right_of_IsBST qb) (bst_advance _ _ vb)
          (fun x m=>(key_advance v _ x).mpr (rc x m)),?_⟩
      intro a am b bm hit
      have frozen:WholeSubtree B v:=by rw [top];exact .right .root
      exact (disjoint_walk vb (requests f l) (fun q m=>lc _ (in_tree m))
        (fun q m inside=>(lt_of_IsBST_left _ _ _ qb (in_tree m)).asymm (gt_of_IsBST_right _ _ _ ab inside))
        frozen a am _ (high _ (in_tree (entry_in bm))) hit).elim
    · refine ⟨fun e em=>(List.mem_append.mp em).elim (common r (fun _ m=>.right m) _ e)
          (common l (fun _ m=>.left m) _ e),
        ir v (IsBST_right_of_IsBST qb) vb rc,
        il _ (IsBST_left_of_IsBST qb) (bst_advance _ _ vb)
          (fun x m=>(key_advance v _ x).mpr (lc x m)),?_⟩
      intro a am b bm hit
      have frozen:WholeSubtree A v:=by rw [top];exact .left .root
      exact (disjoint_walk vb (requests f r) (fun q m=>rc _ (in_tree m))
        (fun q m inside=>(gt_of_IsBST_right _ _ _ qb (in_tree m)).asymm (lt_of_IsBST_left _ _ _ ab inside))
        frozen a am _ (low _ (in_tree (entry_in bm))) hit).elim

end SplayLaminar.Mixed
#print axioms SplayLaminar.Mixed.schedule_future
