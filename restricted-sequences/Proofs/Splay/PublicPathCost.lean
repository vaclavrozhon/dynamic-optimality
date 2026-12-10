import Splay.StaticPathLinear
import AlgoLib.DataStructures.SplayTree.Complexity

/-! The public PATH rotation count is exactly the original library's
physical sequence cost for a word of successful searches. -/
namespace SplayPath
open SplayTree BinaryTree
variable {α : Type} [LinearOrder α]

private theorem sequence_tail {m : Nat} (t : BinaryTree α) (x : α) (xs : Fin m→α)
    (i : Fin (m+1)) : splaySeq t (Fin.cons x xs) i.succ = splaySeq (splay t x) xs i := by
  induction i using Fin.induction with
  | zero => simp [splaySeq,Fin.cons]
  | succ j ih =>
    rw [splaySeq_succ _ _ j.succ,splaySeq_succ _ _ j]
    change splay (splaySeq t (Fin.cons x xs) j.castSucc.succ) (xs j) = _
    rw [ih]

private theorem sequence_cons {m : Nat} (t : BinaryTree α) (x : α) (xs : Fin m→α) :
    splay.sequence_cost t (Fin.cons x xs) = splay.cost t x + splay.sequence_cost (splay t x) xs := by
  unfold splay.sequence_cost
  rw [Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a=>splay.cost a (xs i)) (sequence_tail t x xs i.castSucc)

theorem rotation_cost_eq_sequence (t : BinaryTree α) (w : List α) (bst : t.IsBST)
    (successful : ∀x∈w,x∈t) : (RotationCost t w : ℝ) = splay.sequence_cost t w.get := by
  induction w generalizing t with
  | nil => simp [RotationCost,splay.sequence_cost]
  | cons x xs ih =>
    have get : (x::xs).get = Fin.cons x xs.get := by funext i; cases i using Fin.cases <;> rfl
    have member := successful x List.mem_cons_self
    obtain ⟨l,r,hit⟩:=descend_contains' t x bst member
    have price : splay.cost t x = ((descend t x).2.length : ℝ) := by
      cases eq : descend t x with
      | mk c fs =>
        simp only [eq] at hit
        subst c
        simp [splay.cost,eq]
    have kept : ∀y∈xs, y∈splay t x := by
      intro y mem
      rw [BinaryTree.mem_iff_mem_toKeyList,toKeyList_splay]
      exact BinaryTree.mem_iff_mem_toKeyList.mp (successful y (List.mem_cons_of_mem x mem))
    simp [get,sequence_cons,price,RotationCost,ih _ (IsBST_splay t x bst) kept]

theorem ordinary_sequence_cost_linear : ∃C:Nat,0<C ∧ ∀{α:Type}[LinearOrder α]
    (initial path : BinaryTree α), initial.IsBST → path.IsBST → initial.toKeyList=path.toKeyList →
    PathShape path → splay.sequence_cost initial (preorder path).get ≤ (C:ℝ)*initial.num_nodes := by
  obtain ⟨C,pos,bound⟩:=ordinary_path_rotations
  refine ⟨C,pos,?_⟩
  intro α inst initial path bst ordered keys shape
  have members : ∀x∈preorder path,x∈initial := by
    intro x m
    rw [BinaryTree.mem_iff_mem_toKeyList,keys]
    exact (preorder_perm path).mem_iff.mp m
  rw [←rotation_cost_eq_sequence initial (preorder path) bst members]
  exact_mod_cast bound initial path bst ordered keys shape

#print axioms ordinary_sequence_cost_linear
end SplayPath
