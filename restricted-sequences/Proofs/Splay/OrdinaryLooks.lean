import Splay.LinearDeque
import Solution.EmptyingMod1

/-! Ordinary bottom-up Splay with nondeleting endpoint reads. A LOOK
accesses the actual minimum or maximum and retains the resulting splayed
tree. On each such operation the compiler's pop and reinsertions yield
exactly this tree and the exact original rotation count. -/

namespace DequeSplay.Looks
open SplayTree
open Solution.EmptyingMod1.EmptyingSimInternal

inductive Op (α : Type) where
  | update (o : DequeOp α)
  | lookMin
  | lookMax

variable {α : Type} [LinearOrder α]

def Op.step (t : BinaryTree α) : Op α→BinaryTree α
  | .update o => o.step t
  | .lookMin => match t.minKey? with | none => t | some x => splay t x
  | .lookMax => match t.maxKey? with | none => t | some x => splay t x

noncomputable def Op.cost (t : BinaryTree α) : Op α→ℝ
  | .update o => o.cost t
  | .lookMin => popCost t
  | .lookMax => ejectCost t

def Op.Valid (t : BinaryTree α) : Op α→Prop
  | .update o => o.Valid t
  | .lookMin | .lookMax => t≠.nil

def stepWord (t : BinaryTree α) : Op α→List (DequeOp α)
  | .update o => [o]
  | .lookMin => match t.minKey? with | none=>[] | some x=>[.pop,.push x]
  | .lookMax => match t.maxKey? with | none=>[] | some x=>[.eject,.inject x]

def state4 (t : BinaryTree α) : List (DequeOp α)→BinaryTree α
  | [] => t
  | o::os => state4 (o.step t) os

def legal4 (t : BinaryTree α) : List (DequeOp α)→Prop
  | [] => True
  | o::os => o.Valid t ∧ legal4 (o.step t) os

noncomputable def cost4 (t : BinaryTree α) : List (DequeOp α)→ℝ
  | [] => 0
  | o::os => o.cost t + cost4 (o.step t) os

/-- Leftmost key becomes the new root with an empty left subtree. -/
theorem splay_minimum (t : BinaryTree α) (bst : t.IsBST) {x : α} (xmin : t.minKey?=some x) :
    splay t x=push (pop t) x := by
  obtain ⟨l,r,top⟩ := splay_root_of_contains' t x bst (mem_of_minKey xmin)
  have ord := IsBST_splay t x bst
  have keys := toKeyList_splay t x
  rw [top] at ord keys
  have empty : l=.nil := by
    cases l with
    | nil => rfl
    | node k L R =>
      have before : k<x := BinaryTree.lt_of_IsBST_left _ x r ord .here
      have inside : k∈t := by
        rw [BinaryTree.mem_iff_mem_toKeyList,←keys]; simp [BinaryTree.toKeyList_node]
      exact (not_lt_of_ge (minKey_le_of_mem bst xmin inside) before).elim
  subst l
  simp [push,pop,xmin,top,BinaryTree.right]

/-- Rightmost key becomes the new root with an empty right subtree. -/
theorem splay_maximum (t : BinaryTree α) (bst : t.IsBST) {x : α} (xmax : t.maxKey?=some x) :
    splay t x=inject (eject t) x := by
  obtain ⟨l,r,top⟩ := splay_root_of_contains' t x bst (mem_of_maxKey xmax)
  have ord := IsBST_splay t x bst
  have keys := toKeyList_splay t x
  rw [top] at ord keys
  have empty : r=.nil := by
    cases r with
    | nil => rfl
    | node k L R =>
      have after : x<k := BinaryTree.gt_of_IsBST_right l x _ ord .here
      have inside : k∈t := by
        rw [BinaryTree.mem_iff_mem_toKeyList,←keys]; simp [BinaryTree.toKeyList_node]
      exact (not_lt_of_ge (le_maxKey_of_mem bst xmax inside) after).elim
  subst r
  simp [inject,eject,xmax,top,BinaryTree.left]

theorem step_simulation (t : BinaryTree α) (bst : t.IsBST) (o : Op α) (valid : o.Valid t) :
    legal4 t (stepWord t o) ∧ state4 t (stepWord t o)=o.step t ∧
    cost4 t (stepWord t o)=o.cost t ∧ (o.step t).IsBST ∧ (stepWord t o).length≤2 := by
  cases o with
  | update u =>
    exact ⟨⟨valid,trivial⟩,rfl,by simp [stepWord,cost4,Op.cost],(SplayOrdinary.step_eq _ _ bst valid).2,by simp [stepWord]⟩
  | lookMin =>
    obtain ⟨x,h⟩ := exists_minKey_of_ne_nil valid
    have yes : ∀y∈pop t,x<y := by
      intro y hy
      obtain ⟨inside,ne⟩ := (mem_splay_pop_iff bst h y).mp hy
      exact lt_of_le_of_ne (minKey_le_of_mem bst h inside) ne.symm
    simp only [stepWord,Op.step,h,Op.cost]
    exact ⟨⟨valid,yes,trivial⟩,(splay_minimum t bst h).symm,
      by simp [cost4,DequeOp.cost],IsBST_splay t x bst,by simp⟩
  | lookMax =>
    obtain ⟨x,h⟩ := exists_maxKey_of_ne_nil valid
    have yes : ∀y∈eject t,y<x := by
      intro y hy
      obtain ⟨inside,ne⟩ := (mem_splay_eject_iff bst h y).mp hy
      exact lt_of_le_of_ne (le_maxKey_of_mem bst h inside) ne
    simp only [stepWord,Op.step,h,Op.cost]
    exact ⟨⟨valid,yes,trivial⟩,(splay_maximum t bst h).symm,
      by simp [cost4,DequeOp.cost],IsBST_splay t x bst,by simp⟩

def legal (t : BinaryTree α) : List (Op α)→Prop
  | [] => True
  | o::os => o.Valid t ∧ legal (o.step t) os

noncomputable def cost (t : BinaryTree α) : List (Op α)→ℝ
  | [] => 0
  | o::os => o.cost t + cost (o.step t) os

def state (t : BinaryTree α) : List (Op α)→BinaryTree α
  | [] => t
  | o::os => state (o.step t) os

def compile (t : BinaryTree α) : List (Op α)→List (DequeOp α)
  | [] => []
  | o::os => stepWord t o ++ compile (o.step t) os

private theorem four_append (t : BinaryTree α) (w v : List (DequeOp α)) :
    state4 t (w++v)=state4 (state4 t w) v ∧
    (legal4 t (w++v) ↔ legal4 t w ∧ legal4 (state4 t w) v) ∧
    cost4 t (w++v)=cost4 t w+cost4 (state4 t w) v := by
  induction w generalizing t with
  | nil => simp [state4,legal4,cost4]
  | cons a w ih =>
    obtain ⟨st,leg,fee⟩ := ih (a.step t)
    simp only [List.cons_append,state4,legal4,cost4,st,leg,fee,and_assoc,add_assoc, and_self]

theorem simulation (t : BinaryTree α) (bst : t.IsBST) (w : List (Op α)) (valid : legal t w) :
    legal4 t (compile t w) ∧ state4 t (compile t w)=state t w ∧
    cost4 t (compile t w)=cost t w ∧ (compile t w).length≤2*w.length := by
  induction w generalizing t with
  | nil => simp [legal4,cost4,state4,state,cost,compile]
  | cons o w ih =>
    obtain ⟨leg,st,fee,bst',len⟩ := step_simulation t bst o valid.1
    obtain ⟨leg',st',fee',len'⟩ := ih (o.step t) bst' valid.2
    obtain ⟨after,validity,volume⟩ := four_append t (stepWord t o) (compile (o.step t) w)
    rw [st] at after validity volume
    exact ⟨validity.mpr ⟨leg,leg'⟩,after.trans st',volume.trans (by rw [fee,fee']; rfl),
      by simp only [compile,List.length_append,List.length_cons]; omega⟩

private theorem cons_state (t : BinaryTree α) (o : DequeOp α) (w : List (DequeOp α))
    (i : Fin (w.length+1)) :
    dequeSeq t (o::w).get i.succ = dequeSeq (o.step t) w.get i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [dequeSeq_succ,dequeSeq_succ (o.step t)]
    change (w.get j).step (dequeSeq t (o::w).get j.castSucc.succ)=_
    rw [ih]

theorem official (t : BinaryTree α) (w : List (DequeOp α)) (valid : legal4 t w) :
    ValidDequeSeq t w.get ∧ dequeSequenceCost t w.get=cost4 t w := by
  induction w generalizing t with
  | nil => exact ⟨fun i=>Fin.elim0 i,by simp [dequeSequenceCost,cost4]⟩
  | cons o w ih =>
    obtain ⟨tail,fee⟩ := ih (o.step t) valid.2
    constructor
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact valid.1
      · change (w.get j).Valid (dequeSeq t (o::w).get j.castSucc.succ)
        rw [cons_state]; exact tail j
    · change (∑ i : Fin (w.length+1), ((o::w).get i).cost (dequeSeq t (o::w).get i.castSucc)) = _
      rw [Fin.sum_univ_succ]
      change o.cost t + _ = o.cost t + cost4 (o.step t) w
      apply congrArg (o.cost t+·)
      rw [←fee,dequeSequenceCost]
      apply Finset.sum_congr rfl
      intro i _
      change (w.get i).cost (dequeSeq t (o::w).get i.castSucc.succ)=_
      rw [cons_state]

/-- Ordinary bottom-up Splay with both nondeleting extremal accesses and all
four deque updates, over an arbitrary initial BST and ordered keys. -/
theorem ordinary_looks_linear :
    ∃ C : ℝ, 0<C ∧ ∀ {α : Type} [LinearOrder α] (init : BST α) (w : List (Op α)),
      legal init.tree w → cost init.tree w ≤ C*((init.tree.num_nodes:ℝ)+(w.length:ℝ)) := by
  obtain ⟨C,pos,bound⟩ := DequeSplay.ordinary_deque_linear
  refine ⟨2*C,by positivity,?_⟩
  intro α inst init w legalW
  obtain ⟨valid,_,same,len⟩ := simulation init.tree init.hBST w legalW
  obtain ⟨real,fee⟩ := official _ _ valid
  let V := compile init.tree w
  have total := bound _ _ init V.get rfl real
  rw [fee,same] at total
  have short : ((compile init.tree w).length:ℝ) ≤ 2*(w.length:ℝ) := by exact_mod_cast len
  nlinarith [Nat.cast_nonneg (α:=ℝ) init.tree.num_nodes,
    mul_nonneg (le_of_lt pos) (Nat.cast_nonneg (α:=ℝ) init.tree.num_nodes),
    mul_nonneg (le_of_lt pos) (sub_nonneg.mpr short)]

/-- Literal endpoint path length for a read or deletion; an inserted root
contributes its single new node. -/
def visitOp (t : BinaryTree α) : Op α→Nat
  | .update o => SplayOrdinary.visited t o
  | .lookMin => SplayOrdinary.visited t .pop
  | .lookMax => SplayOrdinary.visited t .eject

def visits (t : BinaryTree α) : List (Op α)→Nat
  | [] => 0
  | o::os => visitOp t o + visits (o.step t) os

theorem visits_eq (t : BinaryTree α) (bst : t.IsBST) (w : List (Op α)) (valid : legal t w) :
    (visits t w : ℝ) = (w.length:ℝ)+cost t w := by
  induction w generalizing t with
  | nil => simp [visits,cost]
  | cons o w ih =>
    have one : (visitOp t o : ℝ) = 1+o.cost t := by
      cases o with
      | update u => exact (SplayOrdinary.step_eq t u bst valid.1).1
      | lookMin => exact (SplayOrdinary.step_eq t .pop bst valid.1).1
      | lookMax => exact (SplayOrdinary.step_eq t .eject bst valid.1).1
    have later := ih (o.step t) (step_simulation t bst o valid.1).2.2.2.1 valid.2
    simp only [visits,cost,Nat.cast_add,List.length_cons,Nat.cast_succ,one,later]
    ring

theorem ordinary_look_visits_linear :
    ∃ C : ℝ, 0<C ∧ ∀ {α : Type} [LinearOrder α] (init : BST α) (w : List (Op α)),
      legal init.tree w → (visits init.tree w:ℝ) ≤ C*((init.tree.num_nodes:ℝ)+(w.length:ℝ)) := by
  obtain ⟨C,pos,bound⟩ := ordinary_looks_linear
  refine ⟨C+1,by linarith,?_⟩
  intro α inst init w valid
  rw [visits_eq init.tree init.hBST w valid]
  nlinarith only [bound init w valid,Nat.cast_nonneg (α:=ℝ) init.tree.num_nodes]

end DequeSplay.Looks
