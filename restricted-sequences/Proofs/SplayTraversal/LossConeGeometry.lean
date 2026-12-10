import SplayTraversal.LossCone
import SplayTraversal.DateFirmArrival

namespace SplayTraversal.Physical.Transfer
open BinaryTree SplayTree SplayOrdinary
noncomputable section

theorem disjoint_losing_cones {T:BinaryTree Nat} {x y z:Nat} (bst:T.IsBST) (has:x∈T)
    (yl:y∈Date.losses (descend T x).2) (zl:z∈Date.losses (descend T x).2)
    {w:Nat} (a:w∈cone (splay T x) y) (b:w∈cone (splay T x) z) : y=z:=by
  let h:=Date.paint (Date.initial T) 1 T x
  have fy:Date.Firm h (splay T x) y:=Date.native_loser_firm bst has (Date.initial_fresh _) (Date.initial_valid bst) yl
  have fz:Date.Firm h (splay T x) z:=Date.native_loser_firm bst has (Date.initial_fresh _) (Date.initial_valid bst) zl
  have yp:=Date.firm_present fy
  have zp:=Date.firm_present fz
  have ord:=IsBST_splay T x bst
  obtain ⟨l,r,eq,sub⟩:=cone_whole ord yp
  have wp:=sub.key_mem (eq ▸ a)
  apply Date.old_firm_date_unique ord wp fy fz ((cone_hit ord wp yp).2 a) ((cone_hit ord wp zp).2 b)
  simp [h,Date.paint,Date.loss_seen bst has yl,Date.loss_seen bst has zl]

private theorem inside_path {T A:BinaryTree Nat} {x z:Nat} (bst:T.IsBST)
    (sub:WholeSubtree A T) (xm:x∈A) (zm:z∈A) (seen:z∈visited T x) : z∈visited A x:=by
  induction sub with
  | root=>exact seen
  | @left p l r sub ih=>
    have smaller:=lt_of_IsBST_left _ _ _ bst (sub.key_mem xm)
    have zp:=lt_of_IsBST_left _ _ _ bst (sub.key_mem zm)
    apply ih (IsBST_left_of_IsBST bst)
    simpa [visited,smaller,smaller.ne,zp.ne] using seen
  | @right p l r sub ih=>
    have larger:=gt_of_IsBST_right _ _ _ bst (sub.key_mem xm)
    have pz:=gt_of_IsBST_right _ _ _ bst (sub.key_mem zm)
    apply ih (IsBST_right_of_IsBST bst)
    simpa [visited,larger.ne',larger.not_gt,pz.ne'] using seen

theorem reach_cone {T:BinaryTree Nat} {x y z:Nat} (bst:T.IsBST) (has:x∈T) (ym:y∈T)
    (seen:z∈visited T x) (below:z∈cone T y) :
    y∈visited T x ∧ (x<y→z ≤ y) ∧ (y<x→y ≤ z) := by
  obtain ⟨l,r,eq,sub⟩:=cone_whole bst ym
  rw [eq] at below
  have q:x∈(.node y l r:BinaryTree Nat):=by
    by_contra miss
    exact missed_keys bst has sub miss below seen
  have atY:=inside_path bst sub q below seen
  have ord:=subtree_bst bst sub
  refine ⟨(hit_root_iff bst has sub).2 q,?_,?_⟩
  · intro xy
    simp only [visited,ite_eq_right xy.ne,ite_eq_left xy,List.mem_cons] at atY
    rcases atY with rfl|lower
    · exact le_rfl
    · exact (lt_of_IsBST_left _ _ _ ord (visited_mem lower)).le
  · intro yx
    simp only [visited,ite_eq_right yx.ne',ite_eq_right yx.not_gt,List.mem_cons] at atY
    rcases atY with rfl|upper
    · exact le_rfl
    · exact (gt_of_IsBST_right _ _ _ ord (visited_mem upper)).le

theorem cone_convex {T:BinaryTree Nat} {y v z:Nat} (bst:T.IsBST) (ym:y∈T)
    (vm:v∈cone T y) (zm:z∈T) (lo:min y v ≤ z) (hi:z ≤ max y v) : z∈cone T y:=by
  obtain ⟨l,r,eq,sub⟩:=cone_whole bst ym
  rw [eq] at vm ⊢
  exact Date.interval_subtree sub bst (.here:y∈(.node y l r:BinaryTree Nat)) vm zm lo hi

end
end SplayTraversal.Physical.Transfer
#print axioms SplayTraversal.Physical.Transfer.disjoint_losing_cones
#print axioms SplayTraversal.Physical.Transfer.reach_cone
