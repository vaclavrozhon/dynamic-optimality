module
public import Splay.InitialSupport
import all Solution.KeyAssignmentSpine

/-! A whole original subtree remains present literally, with all its
internal edges and values, until its original root is reached on a deletion
path. Rights subtrees hanging off a minimum spine are the payloads threaded
unchanged by the original bottom-up pop. -/
@[expose] public section
namespace SplayOrdinary
open SplayTree Solution.KeyAssignmentSpine
variable {α : Type}

inductive WholeSubtree (b : BinaryTree α) : BinaryTree α → Prop
  | root : WholeSubtree b b
  | left {k l r} : WholeSubtree b l → WholeSubtree b (.node k l r)
  | right {k l r} : WholeSubtree b r → WholeSubtree b (.node k l r)

namespace WholeSubtree
variable {b t : BinaryTree α}

theorem key_mem (sub : WholeSubtree b t) {x : α} (inside : x∈b) : x∈t := by
  induction sub with
  | root => exact inside
  | left _ ih => exact BinaryTree.mem_node_iff.mpr (.inr (.inl ih))
  | right _ ih => exact BinaryTree.mem_node_iff.mpr (.inr (.inr ih))

theorem mirrored (sub : WholeSubtree b t) : WholeSubtree b.mirror t.mirror := by
  induction sub with
  | root => exact .root
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

theorem unmirror (sub : WholeSubtree b.mirror t.mirror) : WholeSubtree b t := by
  simpa using sub.mirrored

end WholeSubtree

theorem exists_original_branch {t : BinaryTree α} {x : α} (mem : x∈t) :
    ∃l r, WholeSubtree (.node x l r) t := by
  induction t with
  | nil => exact (BinaryTree.not_mem_nil _ mem).elim
  | node k l r il ir =>
    rcases BinaryTree.mem_node_iff.mp mem with rfl|inL|inR
    · exact ⟨l,r,.root⟩
    · obtain ⟨a,b,here⟩:=il inL; exact ⟨a,b,.left here⟩
    · obtain ⟨a,b,here⟩:=ir inR; exact ⟨a,b,.right here⟩

private def unopened (b : BinaryTree α) (state : BinaryTree α × List (α×BinaryTree α)) : Prop :=
  WholeSubtree b state.1 ∨ ∃p∈state.2,WholeSubtree b p.2

private theorem descend_unopened {x : α} {A B : BinaryTree α}
    (t : BinaryTree α) (acc : List (α×BinaryTree α))
    (miss : x∉leftSpine t) (saved : unopened (.node x A B) (t,acc)) :
    unopened (.node x A B) (descendLeftPoly t acc) := by
  induction t generalizing acc with
  | nil =>
    rcases saved with impossible|prior
    · cases impossible
    · simpa [descendLeftPoly,unopened] using Or.inr (a:=WholeSubtree (.node x A B) .nil) prior
  | node k l r ih _ =>
    cases l with
    | nil =>
      rw [descendLeftPoly]
      rcases saved with place|old
      · cases place with
        | root => exact (miss (by simp [leftSpine])).elim
        | left impossible => cases impossible
        | right inside => exact .inl inside
      · exact .inr old
    | node y l r' =>
      rw [descendLeftPoly]
      apply ih ((k,r)::acc) (fun onPath=>miss (List.mem_append_left _ onPath))
      rcases saved with place|⟨p,row,nested⟩
      · cases place with
        | root => exact (miss (by simp [leftSpine])).elim
        | left inside => exact .inl inside
        | right inside => exact .inr ⟨(k,r),by simp,inside⟩
      · exact .inr ⟨p,List.mem_cons_of_mem _ row,nested⟩

private theorem rebuild_unopened (b c : BinaryTree α) (path : List (α×BinaryTree α))
    (save : unopened b (c,path)) : WholeSubtree b (splayLeftSpinePoly c path) := by
  induction path using List.twoStepInduction generalizing c with
  | nil =>
    rcases save with inside|⟨p,m,_⟩
    · simpa [splayLeftSpinePoly] using inside
    · simp at m
  | singleton v =>
    obtain ⟨k,r⟩:=v
    rw [splayLeftSpinePoly]
    rcases save with inside|⟨a,listed,inside⟩
    · exact .left inside
    · have same : a=(k,r) := List.mem_singleton.mp listed
      subst a; exact .right inside
  | cons_cons v w rest ih _ =>
    obtain ⟨k,l⟩:=v
    obtain ⟨j,r⟩:=w
    rw [splayLeftSpinePoly]
    apply ih (.node k c (.node j l r))
    rcases save with held|⟨q,mem,held⟩
    · exact .inl (.left held)
    · rcases List.mem_cons.mp mem with rfl|mem
      · exact .inl (.right (.left held))
      · rcases List.mem_cons.mp mem with rfl|mem
        · exact .inl (.right (.right held))
        · exact .inr ⟨q,mem,held⟩

private theorem popPoly_preserves {x : α} {a b t : BinaryTree α}
    (whole : WholeSubtree (.node x a b) t) (miss : x∉leftSpine t) :
    WholeSubtree (.node x a b) (popPoly t) := by
  have seen := descend_unopened t [] miss (Or.inl whole)
  exact rebuild_unopened _ _ _ seen

theorem missed_subtree_step [LinearOrder α] {x : α} {a b t : BinaryTree α}
    (op : DequeOp α) (bst : t.IsBST) (valid : op.Valid t) (whole : WholeSubtree (.node x a b) t)
    (miss : x∉removalPath t op) : WholeSubtree (.node x a b) (op.step t) := by
  cases op with
  | push k => exact .right whole
  | inject k => exact .left whole
  | pop =>
    obtain ⟨_,_,_,_,form,_⟩:=pop_spec_poly t bst valid
    simpa [DequeOp.step,form] using popPoly_preserves whole miss
  | eject =>
    obtain ⟨_,_,_,_,form,_⟩:=eject_spec_poly t bst valid
    have old : WholeSubtree (.node x b.mirror a.mirror) t.mirror := whole.mirrored
    have left (v : BinaryTree α) : leftSpine v.mirror=(rightSpine v).reverse := by
      induction v with
      | nil => rfl
      | node k l r _ ih => simp [BinaryTree.mirror,leftSpine,rightSpine,ih]
    have off : x∉leftSpine t.mirror := by simpa [left,removalPath] using miss
    have intact := (popPoly_preserves old off).mirrored
    simpa [DequeOp.step,form,ejectPoly,BinaryTree.mirror] using intact

theorem original_subtree_before {m : ℕ} [LinearOrder α] (init : BST α)
    (ops : Fin m→DequeOp α) (valid : ValidDequeSeq init.tree ops) {x : α} {a b : BinaryTree α}
    (start : WholeSubtree (.node x a b) init.tree) (t : Fin (m+1))
    (miss : ∀i : Fin m,i.val<t.val → x∉removalPath (dequeSeq init.tree ops i.castSucc) (ops i)) :
    WholeSubtree (.node x a b) (dequeSeq init.tree ops t) := by
  induction t using Fin.induction with
  | zero => exact start
  | succ t ih =>
    rw [dequeSeq_step]
    apply missed_subtree_step _ (bst_at init ops valid _) (valid _) (ih (by
      intro i hi; exact miss i (by simp only [Fin.val_succ,Fin.val_castSucc] at *; omega)))
    exact miss t (by simp)

end SplayOrdinary
