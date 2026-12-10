module
public import Solution.KeyAssignmentSpine
import all Solution.KeyAssignmentSpine
public import Mathlib

/-! Genuine endpoint-search node visits in the published ordinary BST.
An extremal insertion accesses its new root, while a deletion visits all
vertices on the search path, including its root and the removed key. -/
@[expose] public section
namespace SplayOrdinary
open SplayTree Solution.KeyAssignmentSpine

def visited {α : Type} (t : BinaryTree α) : DequeOp α → ℕ
  | .push _ | .inject _ => 1
  | .pop => (leftSpine t).length
  | .eject => (rightSpine t).length

private theorem left_len {α : Type} (t : BinaryTree α) :
    (leftSpine t).length = leftSpineLenU (t.map (fun _ => ())) := by
  induction t with
  | nil => rfl
  | node a l r il ir => simp [leftSpine,BinaryTree.map,leftSpineLenU,il,Nat.add_comm]

private theorem right_len {α : Type} (t : BinaryTree α) :
    (rightSpine t).length = rightSpineLenU (t.map (fun _ => ())) := by
  induction t with
  | nil => rfl
  | node a l r il ir => simp [rightSpine,BinaryTree.map,rightSpineLenU,ir,Nat.add_comm]

theorem step_eq {α : Type} [LinearOrder α] (t : BinaryTree α) (o : DequeOp α)
    (bst : t.IsBST) (valid : o.Valid t) :
    (visited t o : ℝ) = 1+o.cost t ∧ (o.step t).IsBST := by
  cases o with
  | push x => exact ⟨by norm_num [visited,DequeOp.cost],isBST_push _ _ bst valid⟩
  | inject x => exact ⟨by norm_num [visited,DequeOp.cost],isBST_inject _ _ bst valid⟩
  | pop =>
    obtain ⟨_,_,_,_,_,cost,_,ordered,_,_⟩ := pop_spec_poly t bst valid
    refine ⟨?_,ordered⟩
    change ((leftSpine t).length:ℝ)=1+popCost t
    rw [cost,←left_len]
    have pos : 1≤(leftSpine t).length := by
      cases t with
      | nil => exact (valid rfl).elim
      | node k l r => simp [leftSpine]
    rw [Nat.cast_sub pos]
    norm_num
  | eject =>
    obtain ⟨_,_,_,_,_,cost,_,ordered,_,_⟩ := eject_spec_poly t bst valid
    refine ⟨?_,ordered⟩
    change ((rightSpine t).length:ℝ)=1+ejectCost t
    rw [cost,←right_len]
    have pos : 1≤(rightSpine t).length := by
      cases t with
      | nil => exact (valid rfl).elim
      | node k l r => simp [rightSpine]
    rw [Nat.cast_sub pos]
    norm_num

def pathVisits {α : Type} [LinearOrder α] {m : ℕ} (t : BinaryTree α)
    (ops : Fin m → DequeOp α) :=
  ∑ i : Fin m, visited (dequeSeq t ops i.castSucc) (ops i)

theorem path_visits_eq {α : Type} [LinearOrder α] {m : ℕ}
    (init : BST α) (ops : Fin m → DequeOp α) (valid : ValidDequeSeq init.tree ops) :
    (pathVisits init.tree ops : ℝ) = (m:ℝ)+dequeSequenceCost init.tree ops := by
  have bst (i : Fin (m+1)) : (dequeSeq init.tree ops i).IsBST := by
    induction i using Fin.induction with
    | zero => exact init.hBST
    | succ i previous =>
      rw [dequeSeq_step]
      exact (step_eq _ _ previous (valid i)).2
  simp only [pathVisits,Nat.cast_sum,dequeSequenceCost]
  calc
    _ = ∑i : Fin m,(1+(ops i).cost (dequeSeq init.tree ops i.castSucc)) :=
      Finset.sum_congr rfl (fun i _ => (step_eq _ _ (bst _) (valid i)).1)
    _ = _ := by simp [Finset.sum_add_distrib]

end SplayOrdinary
