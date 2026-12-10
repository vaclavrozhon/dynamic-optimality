import SplayTraversal.DateFirm
import SplayTraversal.Lifetime

/-! A genuinely visited nonlosing frame owns the closed ray back to the
old query in its literal after-tree, excluding only the query itself. -/
namespace SplayTraversal.Physical.Transfer
open BinaryTree SplayTree SplayOrdinary
noncomputable section

private theorem frame_disjunction (fs:List (Frame Nat)) {y:Nat} (member:y∈fs.map Frame.key) :
    y∈Date.losses fs ∨ y∈(groups .L fs).map Group.winner ∨ y∈(groups .R fs).map Group.winner := by
  induction fs using List.twoStepInduction with
  | nil=>simp at member
  | singleton f=>
    obtain ⟨d,a,u⟩:=f
    cases d <;> simpa [groups,markSingle,Date.losses,Group.winner] using member
  | cons_cons f g fs ih=>
    obtain ⟨d,a,u⟩:=f
    obtain ⟨e,b,v⟩:=g
    simp only [List.map_cons,List.mem_cons] at member
    rcases member with rfl|rfl|later
    · cases d <;> cases e <;> simp [groups,markPair,markSingle,Date.losses,Group.winner]
    · cases d <;> cases e <;> simp [groups,markPair,markSingle,Date.losses,Group.winner]
    · rcases ih later with lose|left|right
      · left
        change y∈(if d=e then b::Date.losses fs else Date.losses fs)
        split
        · exact List.mem_cons_of_mem _ lose
        · exact lose
      · right;left
        rw [groups,List.map_append]
        exact List.mem_append_right _ left
      · right;right
        rw [groups,List.map_append]
        exact List.mem_append_right _ right

private theorem left_span {T:BinaryTree Nat} {y:Nat} (bst:T.IsBST) (on:y∈nearContour .L T) :
    ∃l r,WholeSubtree (.node y l r) T ∧ (∀k∈T,k≤y→k∈(.node y l r:BinaryTree Nat)) := by
  induction T with
  | nil=>contradiction
  | node a l r il ir=>
    rcases List.mem_cons.1 on with rfl|down
    · exact ⟨l,r,.root,fun _ km _=>km⟩
    · obtain ⟨L,R,sub,span⟩:=il (IsBST_left_of_IsBST bst) down
      have ya:=lt_of_IsBST_left _ _ _ bst (sub.key_mem (.here:y∈(.node y L R:BinaryTree Nat)))
      refine ⟨L,R,.left sub,?_⟩
      intro k km ky
      rcases mem_node_iff.1 km with rfl|kl|kr
      · omega
      · exact span _ kl ky
      · have:=gt_of_IsBST_right _ _ _ bst kr;omega

private theorem right_span {T:BinaryTree Nat} {y:Nat} (bst:T.IsBST) (on:y∈nearContour .R T) :
    ∃l r,WholeSubtree (.node y l r) T ∧ (∀k∈T,y≤k→k∈(.node y l r:BinaryTree Nat)) := by
  induction T with
  | nil=>contradiction
  | node a l r il ir=>
    rcases List.mem_cons.1 on with rfl|down
    · exact ⟨l,r,.root,fun _ km _=>km⟩
    · obtain ⟨L,R,sub,span⟩:=ir (IsBST_right_of_IsBST bst) down
      have ay:=gt_of_IsBST_right _ _ _ bst (sub.key_mem (.here:y∈(.node y L R:BinaryTree Nat)))
      refine ⟨L,R,.right sub,?_⟩
      intro k km yk
      rcases mem_node_iff.1 km with rfl|kl|kr
      · omega
      · have:=lt_of_IsBST_left _ _ _ bst kl;omega
      · exact span _ kr yk

theorem winner_interval {T:BinaryTree Nat} {x y:Nat} (bst:T.IsBST) (has:x∈T)
    (seen:y∈visited T x) (ne:y≠x) (won:y∉Date.losses (descend T x).2) :
    ∃l r,WholeSubtree (.node y l r) (splay T x) ∧
      (∀k∈T,x<k→k≤y→k∈(.node y l r:BinaryTree Nat)) ∧
      (∀k∈T,y≤k→k<x→k∈(.node y l r:BinaryTree Nat)) := by
  obtain ⟨l,r,_,shape⟩:=ordinary_groups T x bst has
  let L:=assemble .R l (descend T x).2
  let R:=assemble .L r (descend T x).2
  change splay T x=.node x L R at shape
  have ok:(.node x L R:BinaryTree Nat).IsBST:=shape ▸ IsBST_splay T x bst
  have map_:y∈(descend T x).2.map Frame.key:=by
    rw [visited_native bst has] at seen
    rcases List.mem_append.1 seen with f|root
    · exact List.mem_reverse.1 f
    · exact (ne (List.mem_singleton.1 root)).elim
  have mem {k:Nat} (km:k∈T): k∈(.node x L R:BinaryTree Nat):=
    shape ▸ (mem_iff_mem_toKeyList.2 ((toKeyList_splay T x).symm ▸ mem_iff_mem_toKeyList.1 km))
  rw [shape]
  rcases (frame_disjunction _ map_).resolve_left won with far|near
  · have surf:y∈nearContour .L R:=by
      unfold R assemble
      rw [contour_fold]
      exact List.mem_append_left _ (List.mem_reverse.2 far)
    obtain ⟨u,v,sub,span⟩:=left_span (IsBST_right_of_IsBST ok) surf
    have xy:=gt_of_IsBST_right _ _ _ ok (sub.key_mem (.here:y∈(.node y u v:BinaryTree Nat)))
    refine ⟨u,v,.right sub,?_,fun k _ yk kx=>by omega⟩
    intro k km xk ky
    rcases mem_node_iff.1 (mem km) with rfl|kl|kr
    · omega
    · have:=lt_of_IsBST_left _ _ _ ok kl;omega
    · exact span _ kr ky
  · have surf:y∈nearContour .R L:=by
      unfold L assemble
      rw [contour_fold]
      exact List.mem_append_left _ (List.mem_reverse.2 near)
    obtain ⟨u,v,sub,span⟩:=right_span (IsBST_left_of_IsBST ok) surf
    have yx:=lt_of_IsBST_left _ _ _ ok (sub.key_mem (.here:y∈(.node y u v:BinaryTree Nat)))
    refine ⟨u,v,.left sub,fun k _ xk ky=>by omega,?_⟩
    intro k km yk kx
    rcases mem_node_iff.1 (mem km) with rfl|kl|kr
    · omega
    · exact span _ kl yk
    · have:=gt_of_IsBST_right _ _ _ ok kr;omega

end
end SplayTraversal.Physical.Transfer
#print axioms SplayTraversal.Physical.Transfer.winner_interval
