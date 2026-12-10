import SplayLaminar.NativePrimitive
import Splay.PathClass
import Splay.PathRank
import Mathlib.Tactic

/-! Ordinary static BST traversals, expressed on the original two trees.
A fork is a query node with one nonempty input subtree on either side. -/
namespace SplayTraversal.Public
open SplayTree BinaryTree SplayPath SplayLaminar.Preorder SplayTraversal.Physical Finset Classical
noncomputable section

def occupied {α : Type} : BinaryTree α → Bool
  | .nil => false
  | .node _ _ _ => true

def forks {α : Type} : BinaryTree α → List α
  | .nil => []
  | .node x l r => if occupied l && occupied r then x::(forks l++forks r) else forks l++forks r

theorem forks_sublist {α : Type} (t : BinaryTree α) : (forks t).Sublist (preorder t) := by
  induction t with
  | nil => exact .slnil
  | node x l r hl hr =>
    dsimp only [forks,preorder]
    split
    · exact (hl.append hr).cons₂ _
    · exact (hl.append hr).cons _

theorem mapped_forks {α β : Type} (f : α→β) (t : BinaryTree α) :
    forks (t.map f)=(forks t).map f := by
  have occ (s : BinaryTree α) : occupied (s.map f)=occupied s := by cases s <;> rfl
  induction t with
  | nil => rfl
  | node x l r hl hr =>
    simp only [BinaryTree.map,forks,occ,hl,hr]
    split <;> simp

theorem mapped_preorder {α β : Type} (f : α→β) (t : BinaryTree α) :
    preorder (t.map f)=(preorder t).map f := by
  induction t <;> simp_all [preorder,BinaryTree.map]

private theorem fork_members (t : BinaryTree Nat) (x : Nat) :
    x∈forks t ↔ ∃q∈requests t,q.key=x ∧ occupied q.left=true ∧ occupied q.right=true := by
  induction t with
  | nil => simp [forks,requests]
  | node v l r il ir =>
    simp only [forks,requests,List.mem_cons,List.mem_append]
    by_cases left : occupied l=true <;> by_cases right : occupied r=true <;>
      simp [left,right,il,ir] <;> aesop

private theorem exists_key (s : BinaryTree Nat) : (∃v,v∈s) ↔ occupied s=true := by
  cases s with
  | nil => simp [occupied]
  | node x l r => exact ⟨fun _=>rfl,fun _=>⟨x,Mem.here⟩⟩

theorem fork_count_native (H : Execution) : H.allForks.card = (forks H.input).length := by
  have name (q : Request) (qm : q∈requests H.input) (v : Nat) (vm : v∈q.tree) : v∈H.allNames :=
    List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 ((request_branch qm).key_mem vm))
  have names : H.allForks=(forks H.input).toFinset := by
    ext x
    rw [List.mem_toFinset,fork_members]
    constructor
    · intro h
      obtain ⟨q,qm,⟨_,⟨v,_,vl⟩,⟨w,_,wr⟩⟩,qx⟩ := H.forkNames_iff.1 h
      exact ⟨q,qm,qx,(exists_key _).1 ⟨v,vl⟩,(exists_key _).1 ⟨w,wr⟩⟩
    · rintro ⟨q,qm,qx,left,right⟩
      obtain ⟨v,vl⟩ := (exists_key _).2 left
      obtain ⟨w,wr⟩ := (exists_key _).2 right
      exact H.forkNames_iff.2 ⟨q,qm,⟨name q qm q.key (request_key q),⟨v,name q qm v (.left vl),vl⟩,
        ⟨w,name q qm w (.right wr),wr⟩⟩,qx⟩
  have nd := ((preorder_perm H.input).nodup_iff.2 ((IsBST_iff_toKeyList_sorted _).1 H.inputBST).nodup).sublist (forks_sublist H.input)
  rw [names,List.toFinset_card_of_nodup nd]

end
end SplayTraversal.Public
