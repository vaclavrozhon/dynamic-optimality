import SplayLaminar.MixedSparseCalendar
import SplayLaminar.MixedCenterGeometry

/-! If an earlier row lies in the sibling of a later unfinished subtree,
the genuine search path stays on the earlier side of the real ancestor that
separates them. Extra dictionary keys may occur on either side. -/
namespace SplayLaminar.Mixed
open SplayTree BinaryTree SplayOrdinary SplayLaminar.Preorder SplayTraversal.Physical

def Separated (G:BinaryTree Nat) (a b:Event) : Prop :=
  b.request.key∈a.request.tree ∨ ∃q∈Preorder.requests G, a.request.key∈q.tree ∧ a.request.key≠q.key ∧
    ((q.key<b.request.key ∧ ∀y∈a.hits,y≤q.key) ∨ (b.request.key<q.key ∧ ∀y∈a.hits,q.key≤y))

theorem schedule_separator (G Q T : BinaryTree Nat) (f : Nat→Bool) (qb : Q.IsBST) (tb : T.IsBST)
    (contains : ∀x∈Q,x∈T) (covers:∀q∈Preorder.requests Q,q∈Preorder.requests G) :
    (trace T (requests f Q)).Pairwise (Separated G) := by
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
        Separated G ⟨⟨k,l,r⟩,T⟩ e := .inl (side _ (in_tree (entry_in em)))
    have inL (q) (m:q∈Preorder.requests l):q∈Preorder.requests G := covers q (List.mem_cons_of_mem _ (List.mem_append_left _ m))
    have inR (q) (m:q∈Preorder.requests r):q∈Preorder.requests G := covers q (List.mem_cons_of_mem _ (List.mem_append_right _ m))
    have root:(⟨k,l,r⟩:Request)∈Preorder.requests G:=covers _ List.mem_cons_self
    cases h:f k <;> simp only [requests,h,Bool.false_eq_true,ite_false,ite_true,trace,trace_append,
      List.pairwise_cons,List.pairwise_append]
    · refine ⟨fun e em=>(List.mem_append.mp em).elim (common l (fun _ m=>.left m) _ e)
          (common r (fun _ m=>.right m) _ e),
        il v (IsBST_left_of_IsBST qb) vb lc inL,
        ir _ (IsBST_right_of_IsBST qb) (bst_advance _ _ vb)
          (fun x m=>(key_advance v _ x).mpr (rc x m)) inR,?_⟩
      intro a am b bm
      have frozen:WholeSubtree B v:=by rw [top];exact .right .root
      have bh:=gt_of_IsBST_right _ _ _ qb (in_tree (entry_in bm))
      have al:=lt_of_IsBST_left _ _ _ qb (in_tree (entry_in am))
      refine .inr ⟨⟨k,l,r⟩,root,Mem.left (in_tree (entry_in am)),al.ne,.inl ⟨bh,?_⟩⟩
      intro y hy
      change y≤k
      have m:=Preorder.Execution.outside_history am hy
      change y∈v at m
      rw [top] at m
      rcases mem_node_iff.mp m with eq|yl|yr
      · omega
      · have :=lt_of_IsBST_left _ _ _ ab yl; omega
      · exact (disjoint_walk vb (requests f l) (fun q m=>lc _ (in_tree m))
          (fun q m inside=>(lt_of_IsBST_left _ _ _ qb (in_tree m)).asymm (gt_of_IsBST_right _ _ _ ab inside))
          frozen a am y yr hy).elim
    · refine ⟨fun e em=>(List.mem_append.mp em).elim (common r (fun _ m=>.right m) _ e)
          (common l (fun _ m=>.left m) _ e),
        ir v (IsBST_right_of_IsBST qb) vb rc inR,
        il _ (IsBST_left_of_IsBST qb) (bst_advance _ _ vb)
          (fun x m=>(key_advance v _ x).mpr (lc x m)) inL,?_⟩
      intro a am b bm
      have frozen:WholeSubtree A v:=by rw [top];exact .left .root
      have bl:=lt_of_IsBST_left _ _ _ qb (in_tree (entry_in bm))
      have ah:=gt_of_IsBST_right _ _ _ qb (in_tree (entry_in am))
      refine .inr ⟨⟨k,l,r⟩,root,Mem.right (in_tree (entry_in am)),ah.ne',.inr ⟨bl,?_⟩⟩
      intro y hy
      change k≤y
      have m:=Preorder.Execution.outside_history am hy
      change y∈v at m
      rw [top] at m
      rcases mem_node_iff.mp m with eq|yl|yr
      · omega
      · exact (disjoint_walk vb (requests f r) (fun q m=>rc _ (in_tree m))
          (fun q m inside=>(gt_of_IsBST_right _ _ _ qb (in_tree m)).asymm (lt_of_IsBST_left _ _ _ ab inside))
          frozen a am y yl hy).elim
      · have :=gt_of_IsBST_right _ _ _ ab yr; omega

namespace Execution
variable (H:Execution) (T:BinaryTree Nat)

theorem hit_future_prefix (bst:T.IsBST) (has:∀x∈H.input,x∈T) {i j:Fin H.dates} {y:Nat}
    (ij:i<j) (hit:y∈(H.ambientAt T i).hits) 
    (past : (∀u < i,H.word u<H.word j → H.word u<y) ∧
      (∀u < i,H.word j<H.word u → y<H.word u)) :
    H.word j∈(H.row i).tree := by
  have acts:=List.pairwise_iff_getElem.1
    (schedule_separator H.input H.input T H.rightFirst H.inputBST bst has (fun _ m=>m))
    i.val j.val (by change _<(H.ambientEvents T).length;rw [H.ambient_length];exact i.isLt)
    (by change _<(H.ambientEvents T).length;rw [H.ambient_length];exact j.isLt) ij
  change Separated H.input (H.ambientAt T i) (H.ambientAt T j) at acts
  unfold Separated at acts
  rw [H.ambient_request,H.ambient_request] at acts
  rcases acts with under|⟨q,qm,inside,ne,cut⟩
  · exact under
  obtain ⟨t,tm,eq⟩:=H.request_date qm
  let u:Fin H.dates:=⟨t,tm⟩
  have ui: u < i := by
    rcases lt_trichotomy u i with before|same|after
    · exact before
    · exact (ne ((congrArg (fun h:Fin H.dates=>H.word h) same.symm).trans (congrArg Request.key eq))).elim
    · exact ((H.after after tm).1 (eq.symm ▸ inside)).elim
  have key:H.word u=q.key:=congrArg Request.key eq
  rcases cut with ⟨below,hits⟩|⟨above,hits⟩
  · have order:H.word u<H.word j:=key.symm ▸ below
    exact ((past.1 u ui order).not_ge (key.symm ▸ (hits _ hit))).elim
  · have order:H.word j<H.word u:=key.symm ▸ above
    exact ((past.2 u ui order).not_ge (key.symm ▸ (hits _ hit))).elim

theorem hit_future_subtree (bst:T.IsBST) (has:∀x∈H.input,x∈T) {i j:Fin H.dates} {y:Nat}
    (ij:i<j) (hit:y∈(H.ambientAt T i).hits) (atJ:InComponent H.word j y) :
    H.word j∈(H.row i).tree :=
  H.hit_future_prefix T bst has ij hit ⟨fun u prior=>atJ.1 u (prior.trans ij),
    fun u prior=>atJ.2 u (prior.trans ij)⟩

theorem hit_future_component (bst:T.IsBST) (has:∀x∈H.input,x∈T) {i j:Fin H.dates} {y:Nat}
    (ij:i<j) (hit:y∈(H.ambientAt T i).hits) (atJ:InComponent H.word j y) :
    InComponent H.word i (H.word j) :=
  H.subtree_in_component i (H.hit_future_subtree T bst has ij hit atJ)

end Execution
end SplayLaminar.Mixed
#print axioms SplayLaminar.Mixed.Execution.hit_future_component
