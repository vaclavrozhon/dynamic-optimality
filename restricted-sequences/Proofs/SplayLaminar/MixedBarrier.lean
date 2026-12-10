import SplayLaminar.MixedSchedule
import SplayLaminar.ForkWindows

/-! The complete search path on any earlier row stays on the same side of each
future exterior query as the earlier source. -/
namespace SplayLaminar.Mixed
open SplayTree BinaryTree SplayOrdinary SplayLaminar.Preorder SplayTraversal.Physical

def Barrier (a b : Event) : Prop := b.request.key∉a.request.tree →
  (a.request.key<b.request.key → ∀y∈a.hits,y<b.request.key) ∧
  (b.request.key<a.request.key → ∀y∈a.hits,b.request.key<y)

theorem schedule_barrier (Q T : BinaryTree Nat) (f : Nat→Bool) (qb : Q.IsBST) (tb : T.IsBST)
    (contains : ∀x∈Q,x∈T) : (trace T (requests f Q)).Pairwise Barrier := by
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
        Barrier ⟨⟨k,l,r⟩,T⟩ e := fun outside=>(outside (side _ (in_tree (entry_in em)))).elim
    cases h:f k <;> simp only [requests,h,Bool.false_eq_true,ite_false,ite_true,trace,trace_append,
      List.pairwise_cons,List.pairwise_append]
    · refine ⟨fun e em=>(List.mem_append.mp em).elim (common l (fun _ m=>.left m) _ e)
          (common r (fun _ m=>.right m) _ e),
        il v (IsBST_left_of_IsBST qb) vb lc,
        ir _ (IsBST_right_of_IsBST qb) (bst_advance _ _ vb)
          (fun x m=>(key_advance v _ x).mpr (rc x m)),?_⟩
      intro a am b bm _
      have frozen:WholeSubtree B v:=by rw [top];exact .right .root
      have bh:=gt_of_IsBST_right _ _ _ qb (in_tree (entry_in bm))
      have al:=lt_of_IsBST_left _ _ _ qb (in_tree (entry_in am))
      refine ⟨fun _ y hy=>?_,fun impossible=>by omega⟩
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
        ir v (IsBST_right_of_IsBST qb) vb rc,
        il _ (IsBST_left_of_IsBST qb) (bst_advance _ _ vb)
          (fun x m=>(key_advance v _ x).mpr (lc x m)),?_⟩
      intro a am b bm _
      have frozen:WholeSubtree A v:=by rw [top];exact .left .root
      have bl:=lt_of_IsBST_left _ _ _ qb (in_tree (entry_in bm))
      have ah:=gt_of_IsBST_right _ _ _ qb (in_tree (entry_in am))
      refine ⟨fun impossible=>by omega,fun _ y hy=>?_⟩
      have m:=Preorder.Execution.outside_history am hy
      change y∈v at m
      rw [top] at m
      rcases mem_node_iff.mp m with eq|yl|yr
      · omega
      · exact (disjoint_walk vb (requests f r) (fun q m=>rc _ (in_tree m))
          (fun q m inside=>(gt_of_IsBST_right _ _ _ qb (in_tree m)).asymm (lt_of_IsBST_left _ _ _ ab inside))
          frozen a am y yl hy).elim
      · have :=gt_of_IsBST_right _ _ _ ab yr; omega

end SplayLaminar.Mixed
#print axioms SplayLaminar.Mixed.schedule_barrier
