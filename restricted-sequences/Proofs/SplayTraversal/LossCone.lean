import SplayTraversal.LossWinner
import SplayTraversal.DateRestart

namespace SplayTraversal.Physical.Transfer
open BinaryTree SplayTree SplayOrdinary
noncomputable section

def cone (T:BinaryTree Nat) (y:Nat) := (descend T y).1

theorem cone_whole {T:BinaryTree Nat} {y:Nat} (bst:T.IsBST) (m:y∈T) :
    ∃l r, cone T y=.node y l r ∧ WholeSubtree (.node y l r) T := by
  obtain ⟨l,r,sub⟩:=exists_original_branch m
  exact ⟨l,r,Date.focus_eq bst sub,sub⟩

theorem cone_hit {T:BinaryTree Nat} {x y:Nat} (bst:T.IsBST) (has:x∈T) (ym:y∈T) :
    y∈visited T x ↔ x∈cone T y:=by
  obtain ⟨l,r,eq,sub⟩:=cone_whole bst ym
  exact eq.symm ▸ hit_root_iff bst has sub

private theorem fence {T A:BinaryTree Nat} {x y z:Nat} (bst:T.IsBST) (sub:WholeSubtree A T)
    (xa:x∈A) (ya:y∈A) (zm:z∈T) (outside:z∉A) :
    ∃k∈visited T x,k≠y ∧ min y z ≤ k ∧ k ≤ max y z := by
  induction sub with
  | root=>exact (outside zm).elim
  | @left root l r sub ih=>
    have smaller:=lt_of_IsBST_left _ _ _ bst (sub.key_mem xa)
    have low:=lt_of_IsBST_left _ _ _ bst (sub.key_mem ya)
    rw [visited,if_neg smaller.ne,if_pos smaller]
    rcases mem_node_iff.1 zm with rfl|left|right
    · exact ⟨_,List.mem_cons_self,by omega⟩
    · obtain ⟨k,hit,ne,bounds⟩:=ih (IsBST_left_of_IsBST bst) left
      exact ⟨k,List.mem_cons_of_mem _ hit,ne,bounds⟩
    · have:=gt_of_IsBST_right _ _ _ bst right
      exact ⟨_,List.mem_cons_self,by omega⟩
  | @right root l r sub ih=>
    have bigger:=gt_of_IsBST_right _ _ _ bst (sub.key_mem xa)
    have high:=gt_of_IsBST_right _ _ _ bst (sub.key_mem ya)
    rw [visited,if_neg bigger.ne',if_neg (not_lt_of_ge bigger.le)]
    rcases mem_node_iff.1 zm with rfl|left|right
    · exact ⟨_,List.mem_cons_self,by omega⟩
    · have:=lt_of_IsBST_left _ _ _ bst left
      exact ⟨_,List.mem_cons_self,by omega⟩
    · obtain ⟨k,hit,ne,bounds⟩:=ih (IsBST_right_of_IsBST bst) right
      exact ⟨k,List.mem_cons_of_mem _ hit,ne,bounds⟩

theorem cone_after_miss {T:BinaryTree Nat} {x y:Nat} (bst:T.IsBST) (has:x∈T)
    (ym:y∈T) (miss:y∉visited T x) : cone (splay T x) y=cone T y:=by
  obtain ⟨l,r,focus,sub⟩:=cone_whole bst ym
  exact (Date.focus_eq (IsBST_splay _ _ bst) (ordinary_frozen bst has sub
    (fun q=>miss ((hit_root_iff bst has sub).2 q)))).trans focus.symm

theorem loss_excludes_cohit {T:BinaryTree Nat} {x y z:Nat} (bst:T.IsBST) (has:x∈T)
    (lost:y∈Date.losses (descend T x).2) (seen:z∈visited T x) (ne:z≠y) :
    z∉cone (splay T x) y:=by
  have hit:=Date.loss_seen bst has lost
  obtain ⟨l,r,sub,cl,cr⟩:=Date.native_loser_firm bst has (Date.initial_fresh T) (Date.initial_valid bst) lost
  change z∉(descend (splay T x) y).1
  rw [Date.focus_eq (IsBST_splay _ _ bst) sub]
  intro zm
  rcases mem_node_iff.1 zm with eq|left|right
  · exact ne eq
  · have h:=cl z left
    simp only [Date.paint,ite_eq_left seen,ite_eq_left hit] at h
    omega
  · have h:=cr z right
    simp only [Date.paint,ite_eq_left seen,ite_eq_left hit] at h
    omega

theorem cone_shrinks {T:BinaryTree Nat} {x y:Nat} (bst:T.IsBST) (has:x∈T) (ym:y∈T)
    (noWin:y∈visited T x→y∈Date.losses (descend T x).2) :
    ∀z∈cone (splay T x) y,z∈cone T y:=by
  intro z zm
  by_cases hit:y∈visited T x
  · obtain ⟨a,b,eq,sub⟩:=cone_whole bst ym
    obtain ⟨l,r,post,root⟩:=cone_whole (IsBST_splay _ _ bst) (Date.next_member.2 ym)
    rw [post] at zm
    rw [eq]
    by_contra outside
    have original:z∈T:=Date.next_member.1 (root.key_mem zm)
    obtain ⟨k,seen,ne,lo,hi⟩:=fence bst sub ((hit_root_iff bst has sub).1 hit) .here original outside
    have present:=Date.interval_subtree root (IsBST_splay _ _ bst) (.here:y∈(.node y l r:BinaryTree Nat))
      zm (Date.next_member.2 (visited_mem seen)) lo hi
    exact loss_excludes_cohit bst has (noWin hit) seen ne (post.symm ▸ present)
  · rwa [cone_after_miss bst has ym hit] at zm

end
end SplayTraversal.Physical.Transfer
#print axioms SplayTraversal.Physical.Transfer.cone_shrinks
