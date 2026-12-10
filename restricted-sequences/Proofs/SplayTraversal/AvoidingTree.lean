import Splay.PathClass
import SplayTraversal.PastUpper
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! Canonical BST on a distinct 231-avoiding list of ordered keys. -/
namespace SplayTraversal.Pattern
open BinaryTree SplayTree SplayPath
variable {α : Type} [LinearOrder α]

def Avoids (w : List α) := ∀a b c,[a,b,c].Sublist w → c<a → ¬a<b

def lesser (x : α) (xs : List α) := xs.filter (· < x)
def greater (x : α) (xs : List α) := xs.filter (x < ·)

def inputTree : List α→BinaryTree α
  | [] => .nil
  | x::xs => .node x (inputTree (lesser x xs)) (inputTree (greater x xs))
termination_by w=>w.length
decreasing_by all_goals simp_wf; exact List.length_filter_le ..

theorem avoids_sublist {w v : List α} (avoid : Avoids w) (inner : v.Sublist w) : Avoids v :=
  fun a b c sub=>avoid a b c (sub.trans inner)

private theorem separate (x : α) (xs : List α) (fresh : x∉xs) (avoid : Avoids (x::xs)) :
    xs.filter (· < x)++xs.filter (x < ·)=xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have ne : y≠x := fun eq=>fresh (List.mem_cons.2 (.inl eq.symm))
    have old : x∉ys := fun hm=>fresh (List.mem_cons_of_mem y hm)
    rcases lt_or_gt_of_ne ne with low|hi
    · have inner := avoids_sublist avoid ((List.Sublist.cons y (List.Sublist.refl ys)).cons_cons x)
      simpa [List.filter_cons,low,low.not_gt] using congrArg (List.cons y) (ih old inner)
    · have above (v : α) (m : v∈ys) : x<v := by
        have neq : x≠v := fun eq=>old (eq ▸ m)
        apply lt_of_le_of_ne _ neq
        apply le_of_not_gt
        intro vx
        exact avoid x y v (((List.singleton_sublist.2 m).cons_cons y).cons_cons x) vx hi
      have a : ys.filter (· < x)=[] := List.filter_eq_nil_iff.2 (fun v m=>by simpa using (above v m).not_gt)
      have b : ys.filter (x < ·)=ys := List.filter_eq_self.2 (fun v m=>by simpa using above v m)
      simp [List.filter_cons,hi,hi.not_gt,a,b]

theorem tree_of_avoids (w : List α) (unique : w.Nodup) (avoid : Avoids w) :
    (inputTree w).IsBST ∧ preorder (inputTree w)=w := by
  induction w using inputTree.induct with
  | case1 => simp [inputTree,preorder,IsBST_iff_toKeyList_sorted]
  | case2 x xs hl hr =>
    have fresh := (List.nodup_cons.1 unique).1
    have rest := (List.nodup_cons.1 unique).2
    have no := avoids_sublist avoid (List.Sublist.cons x (List.Sublist.refl xs))
    obtain ⟨lb,left⟩ := hl (rest.filter _) (avoids_sublist no (List.filter_sublist ..))
    obtain ⟨rb,right⟩ := hr (rest.filter _) (avoids_sublist no (List.filter_sublist ..))
    let L:=inputTree (xs.filter (· < x))
    let R:=inputTree (xs.filter (x < ·))
    have low (v : α) (m : v∈L.toKeyList) : v<x := by
      have pm := (preorder_perm L).mem_iff.2 m
      change v∈preorder (inputTree (xs.filter (· < x))) at pm
      change v∈preorder (inputTree (lesser x xs)) at pm
      rw [left] at pm
      exact of_decide_eq_true (List.mem_filter.1 pm).2
    have high (v : α) (m : v∈R.toKeyList) : x<v := by
      have pm := (preorder_perm R).mem_iff.2 m
      change v∈preorder (inputTree (xs.filter (x < ·))) at pm
      change v∈preorder (inputTree (greater x xs)) at pm
      rw [right] at pm
      exact of_decide_eq_true (List.mem_filter.1 pm).2
    rw [inputTree]
    constructor
    · apply (IsBST_iff_toKeyList_sorted _).2
      change (L.toKeyList++[x]++R.toKeyList).Pairwise (·<·)
      rw [List.pairwise_append,List.pairwise_append]
      refine ⟨⟨(IsBST_iff_toKeyList_sorted _).1 lb,by simp,?_⟩,(IsBST_iff_toKeyList_sorted _).1 rb,?_⟩
      · simpa using low
      · intro v vm u um
        rcases List.mem_append.1 vm with lv|ix
        · exact (low v lv).trans (high u um)
        · rcases List.mem_singleton.1 ix with rfl;exact high _ um
    · rw [preorder,left,right]
      exact congrArg (List.cons x) (separate x xs fresh avoid)

#print axioms tree_of_avoids
end SplayTraversal.Pattern
