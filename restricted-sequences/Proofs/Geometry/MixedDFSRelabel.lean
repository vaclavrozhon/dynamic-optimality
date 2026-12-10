import Geometry.MixedDFSNames
import Geometry.PartialGreedyRelabel

namespace DequeSplit.Mixed
open BinaryTree SplayTree
variable {α β : Type}

theorem oriented_map (Q : BinaryTree α) (f : α→Bool) (g : β→Bool) (c : α→β)
    (colors : ∀x∈Q.toKeyList,g (c x)=f x) :
    oriented (Q.map c) g=(oriented Q f).map c := by
  induction Q with
  | nil=>rfl
  | node x l r il ir=>
    have left:=il (fun z m=>colors z (by simp [m]))
    have right:=ir (fun z m=>colors z (by simp [m]))
    have eq:=colors x (by simp)
    simp only [BinaryTree.map,oriented,eq,List.map_cons,left,right]
    split <;> simp

@[simp] theorem oriented_length (Q : BinaryTree α) (c:α→Bool) : (oriented Q c).length=Q.num_nodes := by
  induction Q with
  | nil=>rfl
  | node k l r il ir=>cases eq:c k <;> simp [oriented,eq,il,ir,num_nodes] <;> omega

noncomputable def rankDirections [DecidableEq α] (keys : List α) (f : α→Bool) (i : Nat) : Bool :=
  (keys[i]?).elim false f

theorem rankDirections_at [DecidableEq α] (keys:List α) (f:α→Bool) {x:α} (mem:x∈keys) :
    rankDirections keys f (keys.idxOf x)=f x := by
  simp [rankDirections,List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem mem),List.getElem_idxOf]

theorem index_strict [LinearOrder α] {ks : List α} (ord : ks.Pairwise (·<·))
    {x y : α} (xm:x∈ks) (ym:y∈ks) (xy:x<y) : ks.idxOf x<ks.idxOf y := by
  have a:=List.idxOf_lt_length_of_mem xm
  have b:=List.idxOf_lt_length_of_mem ym
  by_contra! bad
  rcases bad.eq_or_lt with eq|lt
  · have names:=congrArg (fun i=>ks[i]?) eq
    simp only [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,List.getElem_idxOf,Option.some.injEq] at names
    exact xy.ne names.symm
  · have rev:=List.pairwise_iff_getElem.mp ord (ks.idxOf y) (ks.idxOf x) b a lt
    rw [List.getElem_idxOf b,List.getElem_idxOf a] at rev
    exact xy.asymm rev

end DequeSplit.Mixed
