module
public import Splay.OrdinaryVisits
import all Solution.KeyAssignmentSpine

/-! Deleting wholly unvisited hanging subtrees commutes with every actual
extreme deletion, including all its bottom-up rotations. -/
@[expose] public section
namespace SplayOrdinary
open SplayTree Solution.KeyAssignmentSpine
variable {α : Type}

def prune (keep : α → Bool) : BinaryTree α → BinaryTree α
  | .nil => .nil
  | .node x l r =>
    if keep x then .node x (prune keep l) (prune keep r) else .nil

theorem prune_keys (keep : α→Bool) (t : BinaryTree α) :
    (prune keep t).toKeyList.Sublist (t.toKeyList.filter keep) := by
  induction t with
  | nil => simp [prune,BinaryTree.toKeyList]
  | node x l r il ir =>
    cases ok : keep x with
    | false => simp [prune,ok,BinaryTree.toKeyList]
    | true =>
      simpa [prune,ok,BinaryTree.toKeyList,List.filter_append] using
        il.append (ir.cons_cons x)

theorem prune_bst [LinearOrder α] (keep : α→Bool) (t : BinaryTree α) (bst : t.IsBST) :
    (prune keep t).IsBST := by
  rw [IsBST_iff_toKeyList_sorted] at bst ⊢
  exact bst.sublist ((prune_keys keep t).trans (List.filter_sublist ..))

theorem prune_mem (keep : α→Bool) {t : BinaryTree α} {x : α} (mem : x∈prune keep t) : x∈t := by
  rw [BinaryTree.mem_iff_mem_toKeyList] at mem ⊢
  exact (List.mem_filter.mp ((prune_keys keep t).subset mem)).1

theorem prune_left (keep : α→Bool) (t : BinaryTree α)
    (ok : ∀ x∈leftSpine t,keep x=true) : leftSpine (prune keep t)=leftSpine t := by
  induction t with
  | nil => rfl
  | node x l r il ir =>
    have root := ok x (by simp [leftSpine])
    have left (y) (m : y∈leftSpine l) := ok y (by simp [leftSpine,m])
    simp [prune,root,leftSpine,il left]

theorem prune_right (keep : α→Bool) (t : BinaryTree α)
    (ok : ∀ x∈rightSpine t,keep x=true) : rightSpine (prune keep t)=rightSpine t := by
  induction t with
  | nil => rfl
  | node x l r il ir =>
    have root := ok x (by simp [rightSpine])
    have right (y) (m : y∈rightSpine r) := ok y (by simp [rightSpine,m])
    simp [prune,root,rightSpine,ir right]

theorem prune_mirror (keep : α→Bool) (t : BinaryTree α) :
    prune keep t.mirror=(prune keep t).mirror := by
  induction t with
  | nil => rfl
  | node x l r il ir => cases ok : keep x <;> simp [prune,ok,BinaryTree.mirror,il,ir]

private theorem left_mirror (t : BinaryTree α) : leftSpine t.mirror=(rightSpine t).reverse := by
  induction t with
  | nil => rfl
  | node x l r il ir => simp [BinaryTree.mirror,leftSpine,rightSpine,ir]

private def trimFrame (keep : α→Bool) (v : α×BinaryTree α) := (v.1,prune keep v.2)

private theorem descend_fringe (keep : α→Bool) (t : BinaryTree α) (acc : List (α×BinaryTree α))
    (ok : ∀x∈leftSpine t,keep x=true) :
    descendLeftPoly (prune keep t) (acc.map (trimFrame keep)) =
      (prune keep (descendLeftPoly t acc).1,(descendLeftPoly t acc).2.map (trimFrame keep)) := by
  induction t generalizing acc with
  | nil => simp [prune,descendLeftPoly]
  | node x l r ih _ =>
    have root := ok x (by simp [leftSpine])
    have left (y) (m : y∈leftSpine l) := ok y (by simp [leftSpine,m])
    cases l with
    | nil => simp [prune,root,descendLeftPoly]
    | node y a b =>
      have ky := left y (by simp [leftSpine])
      simpa [prune,root,ky,descendLeftPoly,trimFrame] using ih ((x,r)::acc) left

private theorem frames_kept (keep : α→Bool) (t : BinaryTree α) (acc : List (α×BinaryTree α))
    (ok : ∀x∈leftSpine t,keep x=true) (old : ∀v∈acc,keep v.1=true) :
    ∀v∈(descendLeftPoly t acc).2,keep v.1=true := by
  induction t generalizing acc with
  | nil => simpa [descendLeftPoly] using old
  | node x l r ih _ =>
    have root := ok x (by simp [leftSpine])
    have left (y) (m : y∈leftSpine l) := ok y (by simp [leftSpine,m])
    cases l with
    | nil => simpa [descendLeftPoly] using old
    | node y a b =>
      simp only [descendLeftPoly]
      apply ih ((x,r)::acc) left
      intro v hv
      rcases List.mem_cons.mp hv with rfl|prior
      · exact root
      · exact old _ prior

private theorem rebuild_fringe (keep : α→Bool) (t : BinaryTree α) (path : List (α×BinaryTree α))
    (ok : ∀v∈path,keep v.1=true) :
    prune keep (splayLeftSpinePoly t path) =
      splayLeftSpinePoly (prune keep t) (path.map (trimFrame keep)) := by
  induction path using List.twoStepInduction generalizing t with
  | nil => rfl
  | singleton p =>
    obtain ⟨x,r⟩:=p
    simpa [splayLeftSpinePoly,prune,trimFrame] using ok (x,r) (by simp)
  | cons_cons p q rest ih _ =>
    obtain ⟨x,A⟩:=p
    obtain ⟨y,B⟩:=q
    have kx := ok (x,A) (by simp)
    have ky := ok (y,B) (by simp)
    have kr (v) (m : v∈rest) := ok v (by simp [m])
    simpa [splayLeftSpinePoly,prune,trimFrame,kx,ky] using
      ih (.node x t (.node y A B)) kr

private theorem popPoly_fringe (keep : α→Bool) (t : BinaryTree α)
    (ok : ∀x∈leftSpine t,keep x=true) : prune keep (popPoly t)=popPoly (prune keep t) := by
  unfold popPoly
  have start := descend_fringe keep t [] ok
  rw [List.map_nil] at start
  rw [start]
  exact rebuild_fringe _ _ _ (frames_kept keep t [] ok (by simp))

theorem prune_pop [LinearOrder α] (keep : α→Bool) (t : BinaryTree α) (bst : t.IsBST)
    (ne : t≠.nil) (ok : ∀x∈leftSpine t,keep x=true) :
    prune keep (pop t)=pop (prune keep t) := by
  have nonempty : prune keep t ≠ .nil := by
    intro h
    have eq := prune_left keep t ok
    rw [h] at eq
    cases t with
    | nil => exact ne rfl
    | node x l r => simp [leftSpine] at eq
  obtain ⟨_,_,_,_,original,_⟩:=pop_spec_poly t bst ne
  obtain ⟨_,_,_,_,restricted,_⟩:=pop_spec_poly _ (prune_bst keep t bst) nonempty
  rw [original,restricted]
  exact popPoly_fringe keep t ok

theorem prune_eject [LinearOrder α] (keep : α→Bool) (t : BinaryTree α) (bst : t.IsBST)
    (ne : t≠.nil) (ok : ∀x∈rightSpine t,keep x=true) :
    prune keep (eject t)=eject (prune keep t) := by
  have nonempty : prune keep t ≠ .nil := by
    intro h
    have eq := prune_right keep t ok
    rw [h] at eq
    cases t with
    | nil => exact ne rfl
    | node x l r => simp [rightSpine] at eq
  obtain ⟨_,_,_,_,original,_⟩:=eject_spec_poly t bst ne
  obtain ⟨_,_,_,_,restricted,_⟩:=eject_spec_poly _ (prune_bst keep t bst) nonempty
  rw [original,restricted]
  have mirrorOK (x) (m:x∈leftSpine t.mirror) := ok x (by simpa [left_mirror] using m)
  simp only [ejectPoly,prune_mirror,popPoly_fringe keep t.mirror mirrorOK]

end SplayOrdinary
