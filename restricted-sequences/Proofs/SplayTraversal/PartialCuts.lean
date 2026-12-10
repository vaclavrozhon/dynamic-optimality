import SplayTraversal.PastUpper
import Mathlib.Tactic

/-! Running lower search boundaries on an arbitrary distinct 231-avoiding
subsequence of an ordered dictionary. An increase exposes precisely the
untouched right subtree of its original guard. -/
namespace SplayTraversal.Physical.Gap
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section
variable {m : Nat}

def boundary (w : Fin m→Nat) (i : Fin m) : Nat :=
  (Iio i).sup (fun u=>if w u < w i then w u+1 else 0)

theorem boundary_le (w : Fin m→Nat) (i : Fin m) : boundary w i≤w i := by
  apply Finset.sup_le
  intro u _
  split <;> omega

theorem prior_le (w : Fin m→Nat) {u i : Fin m} (ui : u < i) (sm : w u < w i) :
    w u+1≤boundary w i := by
  have h:=Finset.le_sup (f:=fun j=>if w j < w i then w j+1 else 0) (mem_Iio.2 ui)
  simpa [boundary,sm] using h

theorem boundary_guard (w : Fin m→Nat) (i : Fin m) (pos : 0 < boundary w i) :
    ∃u : Fin m,u < i ∧ w u < w i ∧ w u+1=boundary w i := by
  have populated : (Iio i).Nonempty := by
    by_contra! empty
    simp [boundary,empty] at pos
  obtain ⟨u,um,eq⟩:=(Iio i).exists_mem_eq_sup populated (fun j=>if w j < w i then w j+1 else 0)
  change boundary w i=_ at eq
  split at eq
  · exact ⟨u,mem_Iio.1 um,by assumption,eq.symm⟩
  · omega

theorem boundary_mono (w : Fin m→Nat) (avoid : Avoid231 w) (distinct : Function.Injective w) :
    Monotone (boundary w) := by
  intro i j ij
  by_cases pos : 0 < boundary w i
  · obtain ⟨u,ui,sm,eq⟩:=boundary_guard w i pos
    exact eq ▸ prior_le w (ui.trans_le ij) (past_lower_safe w avoid distinct ui ij sm)
  · omega

theorem guard_before_change (w : Fin m→Nat) (distinct : Function.Injective w)
    (i : Fin m) (pos : 0 < boundary w i) (first : ∀j : Fin m,j < i → boundary w j < boundary w i) :
    ∃u : Fin m,u < i ∧ w u+1=boundary w i ∧ ∀j : Fin m,u < j → j < i → w j < w u := by
  obtain ⟨u,ui,_,eq⟩:=boundary_guard w i pos
  refine ⟨u,ui,eq,fun j uj ji=>?_⟩
  have notLess (h : w u < w j) : False := by
    have later:=prior_le w uj h
    have lt:=first j ji
    omega
  exact lt_of_le_of_ne (le_of_not_gt notLess) (distinct.ne uj.ne.symm)

theorem change_subtree {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (distinct : Function.Injective w)
    (i : Fin m) (pos : 0 < boundary w i) (first : ∀j : Fin m,j < i → boundary w j < boundary w i) :
    ∃R : BinaryTree Nat,WholeSubtree R (splaySeq T w i.castSucc) ∧
      (∀x∈R,boundary w i≤x) ∧
      ∀x∈splaySeq T w i.castSucc,boundary w i≤x→x∈R := by
  obtain ⟨u,ui,gap,quiet⟩:=guard_before_change w distinct i pos first
  obtain ⟨L,R,root⟩:=splay_root_of_contains' (splaySeq T w u.castSucc) (w u)
    (seq_bst bst _ _) (seq_member (has u) _ _)
  have after : splaySeq T w u.succ=.node (w u) L R := (splaySeq_succ ..).trans root
  have sorted:=seq_bst bst w u.succ
  rw [after] at sorted
  have large (x : Nat) (hit : x∈R) : boundary w i≤x := gap ▸ gt_of_IsBST_right _ _ _ sorted hit
  have original : WholeSubtree R (splaySeq T w u.succ) := by rw [after];exact .right .root
  refine ⟨R,seq_frozen w bst has u.succ i.castSucc (show u.val+1 ≤ i.val from ui) original ?_,large,?_⟩
  · intro j uj ji hit
    exact lt_asymm (quiet j uj ji) (gt_of_IsBST_right _ _ _ sorted hit)
  · intro x xm hi
    have prior : x∈splaySeq T w u.succ := by
      rw [mem_iff_mem_toKeyList,seq_keys] at xm ⊢
      exact xm
    rw [after,mem_node_iff] at prior
    rcases prior with eq|left|right
    · omega
    · have := lt_of_IsBST_left _ _ _ sorted left
      omega
    · exact right

#print axioms change_subtree
end
end SplayTraversal.Physical.Gap
