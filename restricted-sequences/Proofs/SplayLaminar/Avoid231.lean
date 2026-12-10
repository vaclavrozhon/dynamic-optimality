module
public import SplayLaminar.VisitCost
public import SplayTraversal.PastUpper
import Mathlib.Tactic

/-! Bridge the native historical-visit assays for arbitrary 231-avoiding
words to the literal word of the two-BST preorder execution. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayTraversal.Physical

def NoLaterCross (a b c : Request) : Prop := c.key<a.key → ¬a.key<b.key
def SafeList : List Request→Prop
  | [] => True
  | a::xs => xs.Pairwise (NoLaterCross a) ∧ SafeList xs

private theorem pairwise_univ {σ : Type} {R : σ→σ→Prop} (as : List σ)
    (prop : ∀a∈as,∀b∈as,R a b) : as.Pairwise R := by
  induction as with
  | nil => exact .nil
  | cons a xs ih =>
    exact .cons (fun x xm=>prop a List.mem_cons_self _ (List.mem_cons_of_mem _ xm))
      (ih (fun _ um _ vm=>prop _ (List.mem_cons_of_mem _ um) _ (List.mem_cons_of_mem _ vm)))

theorem safe_join {L R : List Request} (left : SafeList L) (right : SafeList R)
    (sort : ∀a∈L,∀b∈R,a.key<b.key) : SafeList (L++R) := by
  induction L with
  | nil => exact right
  | cons a xs ih =>
    have early (v : Request) (vm : v∈R) : a.key<v.key := sort _ List.mem_cons_self _ vm
    refine ⟨List.pairwise_append.2 ⟨left.1,pairwise_univ R (fun _ _ v vm impossible=>
      False.elim (lt_asymm (early v vm) impossible)),fun _ _ v vm impossible=>
      False.elim (lt_asymm (early v vm) impossible)⟩,?_⟩
    exact ih left.2 (fun _ xm _ ym=>sort _ (List.mem_cons_of_mem _ xm) _ ym)

theorem safe_preorder (Q : BinaryTree Nat) (bst : Q.IsBST) : SafeList (requests Q) := by
  induction Q with
  | nil => trivial
  | node k l r il ir =>
    have lower (v : Request) (mem : v∈requests l) : v.key<k := lt_of_IsBST_left _ _ _ bst (request_in mem)
    have upper (v : Request) (mem : v∈requests r) : k<v.key := gt_of_IsBST_right _ _ _ bst (request_in mem)
    refine ⟨List.pairwise_append.2 ⟨pairwise_univ _ ?_,pairwise_univ _ ?_,?_⟩,
      safe_join (il (IsBST_left_of_IsBST bst)) (ir (IsBST_right_of_IsBST bst))
        (fun _ lm _ rm=>(lower _ lm).trans (upper _ rm))⟩
    · intro a am b bm _;exact (lt_asymm (lower _ am))
    · intro a am b bm bad;exact False.elim (lt_asymm (upper _ bm) bad)
    · intro a am b bm bad;exact False.elim (lt_asymm (upper _ bm) bad)

theorem no_three {as : List Request} (safe : SafeList as) {i j k : Nat} (ij : i<j) (jk : j<k)
    (last : k<as.length) : NoLaterCross as[i] as[j] as[k] := by
  induction as generalizing i j k with
  | nil => simp at last
  | cons a xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k =>
          have good : k<xs.length := by simpa using last
          have before : j<k := by omega
          exact List.pairwise_iff_getElem.1 safe.1 j k (before.trans good) good before
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k => exact ih safe.2 (by omega : i<j) (by omega : j<k) (by simpa using last)

namespace Execution
variable (H : Execution)
theorem word_injective : Function.Injective H.word := by
  intro i j eq
  exact Fin.ext (H.row_injective i.isLt j.isLt eq)

theorem avoids231 : Avoid231 H.word := by
  intro i j k ij jk
  have same : H.events.map Event.request=requests H.input := trace_keys _ _
  have good := safe_preorder H.input H.inputBST
  rw [←same] at good
  have endp : k.val<(H.events.map Event.request).length := by rw [List.length_map];exact k.isLt
  have x := no_three (i:=i.val) (j:=j.val) good ij jk endp
  unfold word row
  rw [H.at_eq i.isLt,H.at_eq j.isLt,H.at_eq k.isLt]
  simp only [List.getElem_map,NoLaterCross] at x
  exact x

end Execution
#print axioms Execution.avoids231
end SplayLaminar.Preorder
