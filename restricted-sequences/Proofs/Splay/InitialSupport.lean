module
public import Splay.InitialFringe
import all Solution.KeyAssignmentSpine

/-! A deletion never removes a key outside its visited path. Therefore a
key present initially and never visited survives every operation, ruling
out even a later reinsertion of the same value. -/
@[expose] public section
namespace SplayOrdinary
open SplayTree Solution.KeyAssignmentSpine
variable {α : Type} [LinearOrder α]

def removalPath (t : BinaryTree α) : DequeOp α → List α
  | .pop => leftSpine t
  | .eject => rightSpine t
  | _ => []

def updateKeys (t : BinaryTree α) : DequeOp α → List α
  | .push x | .inject x => [x]
  | .pop => leftSpine t
  | .eject => rightSpine t

omit [LinearOrder α] in
private theorem min_on_path {t : BinaryTree α} {x : α} (eq : t.minKey?=some x) :
    x∈leftSpine t := by
  induction t with
  | nil => simp [BinaryTree.minKey?] at eq
  | node k l r ih _ =>
    cases prev : l.minKey? with
    | none =>
      have same : k=x := by simpa [BinaryTree.minKey?,prev] using eq
      simp [leftSpine,same]
    | some y =>
      have same : y=x := by simpa [BinaryTree.minKey?,prev] using eq
      subst y
      simp [leftSpine,ih prev]

omit [LinearOrder α] in
private theorem max_on_path {t : BinaryTree α} {x : α} (eq : t.maxKey?=some x) :
    x∈rightSpine t := by
  induction t with
  | nil => simp [BinaryTree.maxKey?] at eq
  | node k l r _ ih =>
    cases prev : r.maxKey? with
    | none =>
      have same : k=x := by simpa [BinaryTree.maxKey?,prev] using eq
      simp [rightSpine,same]
    | some y =>
      have same : y=x := by simpa [BinaryTree.maxKey?,prev] using eq
      subst y
      simp [rightSpine,ih prev]

private theorem survives_missed {t : BinaryTree α} {x : α} (o : DequeOp α) (bst : t.IsBST)
    (valid : o.Valid t) (live : x∈t) (miss : x∉removalPath t o) : x∈o.step t := by
  cases o with
  | push y => exact BinaryTree.mem_node_iff.mpr (.inr (.inr live))
  | inject y => exact BinaryTree.mem_node_iff.mpr (.inr (.inl live))
  | pop =>
    obtain ⟨y,extreme,_,_,_,_,keys,_⟩:=pop_spec_poly t bst valid
    have ne : x≠y := fun same=>miss (same ▸ min_on_path extreme)
    rw [BinaryTree.mem_iff_mem_toKeyList,keys] at live
    exact BinaryTree.mem_iff_mem_toKeyList.mpr ((List.mem_cons.mp live).resolve_left ne)
  | eject =>
    obtain ⟨y,extreme,_,_,_,_,keys,_⟩:=eject_spec_poly t bst valid
    have ne : x≠y := fun same=>miss (same ▸ max_on_path extreme)
    rw [BinaryTree.mem_iff_mem_toKeyList,keys] at live
    apply BinaryTree.mem_iff_mem_toKeyList.mpr
    exact (List.mem_append.mp live).resolve_right (by simpa using ne)

theorem bst_at {m : ℕ} (init : BST α) (ops : Fin m→DequeOp α)
    (valid : ValidDequeSeq init.tree ops) (i : Fin (m+1)) : (dequeSeq init.tree ops i).IsBST := by
  induction i using Fin.induction with
  | zero => exact init.hBST
  | succ i previous =>
    rw [dequeSeq_step]
    exact (step_eq _ _ previous (valid i)).2

theorem live_before_first_visit {m : ℕ} (init : BST α) (ops : Fin m→DequeOp α)
    (valid : ValidDequeSeq init.tree ops) {x : α} (old : x∈init.tree) (t : Fin (m+1))
    (miss : ∀i : Fin m,i.val<t.val → x∉removalPath (dequeSeq init.tree ops i.castSucc) (ops i)) :
    x∈dequeSeq init.tree ops t := by
  induction t using Fin.induction with
  | zero => exact old
  | succ t ih =>
    rw [dequeSeq_step]
    apply survives_missed _ (bst_at init ops valid _) (valid _) (ih (by
      intro i hi; exact miss i (by simp only [Fin.val_succ,Fin.val_castSucc] at *; omega)))
    exact miss t (by simp)

def searched {m : ℕ} (init : BST α) (ops : Fin m→DequeOp α) : Finset α :=
  Finset.univ.biUnion (fun i=> (removalPath (dequeSeq init.tree ops i.castSucc) (ops i)).toFinset)

@[simp] theorem mem_searched {m : ℕ} {init : BST α} {ops : Fin m→DequeOp α} {x : α} :
    x∈searched init ops ↔ ∃i:Fin m,x∈removalPath (dequeSeq init.tree ops i.castSucc) (ops i) := by
  simp [searched]

def keepValue {m : ℕ} (init : BST α) (ops : Fin m→DequeOp α) (x : α) : Bool :=
  decide (x∉init.tree.toKeyList ∨ x∈searched init ops)

theorem keep_updates {m : ℕ} (init : BST α) (ops : Fin m→DequeOp α)
    (valid : ValidDequeSeq init.tree ops) (i : Fin m) (x : α)
    (used : x∈updateKeys (dequeSeq init.tree ops i.castSucc) (ops i)) : keepValue init ops x=true := by
  apply decide_eq_true
  by_cases initial : x∈init.tree.toKeyList
  · right
    by_contra never
    have missed (j : Fin m) : x∉removalPath (dequeSeq init.tree ops j.castSucc) (ops j) :=
      fun path=>never (mem_searched.mpr ⟨j,path⟩)
    have present := live_before_first_visit init ops valid (BinaryTree.mem_iff_mem_toKeyList.mpr initial)
      i.castSucc (fun j _=>missed j)
    have legal := valid i
    cases row : ops i with
    | pop => exact missed i (by simpa [row,removalPath] using (show x∈_ from (by simpa [row,updateKeys] using used)))
    | eject => exact missed i (by simpa [row,removalPath] using (show x∈_ from (by simpa [row,updateKeys] using used)))
    | push y =>
      have eq : x=y := by simpa [row,updateKeys] using used
      rw [row] at legal
      exact (lt_irrefl x) (eq ▸ legal x present)
    | inject y =>
      have eq : x=y := by simpa [row,updateKeys] using used
      rw [row] at legal
      exact (lt_irrefl x) (eq ▸ legal x present)
  · exact .inl initial

end SplayOrdinary
