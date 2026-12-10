module
public import SplayLaminar.FreshCost
import Mathlib.Tactic

/-! At a retained row discard entire daughters containing no retained
requests. Each actual original key is ever discarded on at most one
such row, even with arbitrarily many unretained queries between rows. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section

def Dropped (R : Finset Nat) (q : Request) (y : Nat) : Prop :=
  (y∈q.left ∧ ∀z∈R,z∉q.left) ∨ (y∈q.right ∧ ∀z∈R,z∉q.right)

theorem dropped_mem {R : Finset Nat} {q : Request} {y : Nat} (h : Dropped R q y) : y∈q.tree := by
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · exact mem_node_iff.2 (.inr (.inl h))
  · exact mem_node_iff.2 (.inr (.inr h))

theorem subtree_ordered {Q T : BinaryTree Nat} (sub : WholeSubtree T Q) (bst : Q.IsBST) : T.IsBST := by
  induction sub with
  | root => exact bst
  | left _ ih => exact ih (IsBST_left_of_IsBST bst)
  | right _ ih => exact ih (IsBST_right_of_IsBST bst)

theorem drop_opaque {a b : Request} {R : Finset Nat} {x : Nat} (bst : a.tree.IsBST)
    (within : WholeSubtree b.tree a.tree) (neq : b.key≠a.key) (live : b.key∈R)
    (drop : Dropped R a x) : x∉b.tree := by
  intro bx
  have separate {z : Nat} (l : z∈a.left) (r : z∈a.right) : False :=
    lt_asymm (lt_of_IsBST_left _ _ _ bst l) (gt_of_IsBST_right _ _ _ bst r)
  obtain ⟨p,L,R'⟩ := a
  cases within with
  | root => exact neq rfl
  | left branch =>
    rcases drop with ⟨_,none⟩|⟨xr,_⟩
    · exact none _ live (branch.key_mem (request_key b))
    · exact separate (branch.key_mem bx) xr
  | right branch =>
    rcases drop with ⟨xl,_⟩|⟨_,none⟩
    · exact separate xl (branch.key_mem bx)
    · exact none _ live (branch.key_mem (request_key b))

namespace Execution
variable (H : Execution)
def discarded (R : Finset Nat) (t : Nat) :=
  H.allNames.filter (fun x=>Dropped R (H.row t) x)

theorem all_names_size : H.allNames.card≤H.dates := by
  have sub : H.allNames⊆(range H.dates).image (fun t=>(H.row t).key) := by
    intro x xm
    obtain ⟨t,tm,eq⟩ := H.query_date (mem_iff_mem_toKeyList.2 (List.mem_toFinset.1 xm))
    exact mem_image.2 ⟨t,mem_range.2 tm,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

theorem discard_before {R : Finset Nat} {s t x : Nat} (st : s<t) (tm : t∈H.rowsOf R)
    (retired : x∈H.discarded R s) : x∉(H.row t).tree := by
  have live := mem_range.1 (mem_filter.1 tm).1
  have sub := request_branch (H.row_mem (st.trans live))
  have drop := (mem_filter.1 retired).2
  intro later
  have nested := (H.after st live).2 x (dropped_mem drop) later
  have ne : (H.row t).key≠(H.row s).key := by
    intro eq;exact (Nat.ne_of_lt st) (H.row_injective (st.trans live) live eq.symm)
  exact drop_opaque (subtree_ordered sub H.inputBST) nested ne (mem_filter.1 tm).2 drop later

theorem discarded_total (R : Finset Nat) : (∑t∈H.rowsOf R,(H.discarded R t).card)≤H.dates := by
  have disjoint : ∀i∈H.rowsOf R,∀j∈H.rowsOf R,i≠j→Disjoint (H.discarded R i) (H.discarded R j) := by
    intro i im j jm ne
    apply disjoint_left.2
    intro x xi xj
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact H.discard_before ij jm xi (dropped_mem (mem_filter.1 xj).2)
    · exact H.discard_before ji im xj (dropped_mem (mem_filter.1 xi).2)
  have count := Finset.card_biUnion (s:=H.rowsOf R) (t:=H.discarded R) disjoint
  have subset : (H.rowsOf R).biUnion (H.discarded R)⊆H.allNames := by
    intro x xm
    obtain ⟨t,_,xt⟩ := mem_biUnion.1 xm
    exact (mem_filter.1 xt).1
  exact count.ge.trans ((card_le_card subset).trans H.all_names_size)

#print axioms discarded_total
end Execution
end
end SplayLaminar.Preorder
