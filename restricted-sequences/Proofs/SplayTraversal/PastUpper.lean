module
public import SplayTraversal.Lifetime

/-! On a 231-avoiding query permutation, the least previously queried
upper key blocks all larger keys on the real ordinary-Splay path.
The guard proof works for every 231-avoiding distinct word contained
in the initial dictionary, including nonexhaustive words. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {α : Type} [LinearOrder α] {m : Nat}

def Avoid231 (w : Fin m→α) : Prop :=
  ∀i j k : Fin m, i < j → j < k → w k < w i → ¬w i < w j

omit [LinearOrder α] in
theorem nested_subtree {a b c : BinaryTree α}
    (ab : WholeSubtree a b) (bc : WholeSubtree b c) : WholeSubtree a c := by
  induction bc with
  | root => exact ab
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem missed_keys {x z : α} {t b : BinaryTree α} (bst : t.IsBST) (has : x∈t)
    (whole : WholeSubtree b t) (miss : x∉b) (inB : z∈b) : z∉visited t x := by
  obtain ⟨l,r,sub⟩ := exists_original_branch inB
  intro seen
  exact miss (sub.key_mem ((hit_root_iff bst has (nested_subtree sub whole)).mp seen))

theorem upper_block {t : BinaryTree α} (w : Fin m→α) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) {u j : Fin m} (old : u < j) (upper : w j < w u)
    {z : α} (higher : w u < z) : z∉visited (splaySeq t w j.castSucc) (w j) := by
  intro hit
  have zu : z∈splaySeq t w u.succ := by
    have mem := mem_iff_mem_toKeyList.mp (visited_mem hit)
    rw [seq_keys] at mem
    rw [mem_iff_mem_toKeyList,seq_keys]
    exact mem
  obtain ⟨l,r,root⟩ := splay_root_of_contains' (splaySeq t w u.castSucc) (w u)
    (seq_bst bst _ _) (seq_member (has u) _ _)
  have after : splaySeq t w u.succ=.node (w u) l r := by rw [splaySeq_succ,root]
  have bstu := seq_bst bst w u.succ
  rw [after] at bstu zu
  have zr : z∈r := by
    rcases mem_node_iff.mp zu with eq|left|right
    · exact False.elim ((ne_of_gt higher) eq)
    · exact False.elim ((not_lt_of_ge higher.le) (lt_of_IsBST_left _ _ _ bstu left))
    · exact right
  have rr : WholeSubtree r (splaySeq t w u.succ) := by rw [after]; exact .right .root
  have later : WholeSubtree r (splaySeq t w j.castSucc) := by
    apply seq_frozen w bst has u.succ j.castSucc (show u.val+1 ≤ j.val from old) rr
    intro i ui ij h
    exact av u i j ui ij upper (gt_of_IsBST_right _ _ _ bstu h)
  exact missed_keys (seq_bst bst _ _) (seq_member (has j) _ _) later
    (fun h=>(not_lt_of_ge upper.le) (gt_of_IsBST_right _ _ _ bstu h)) zr hit

theorem unique_past_upper {t : BinaryTree α} (w : Fin m→α) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (j : Fin m) {u v : Fin m} (uj : u < j) (vj : v < j)
    (up : w j < w u) (vp : w j < w v)
    (seenU : w u∈visited (splaySeq t w j.castSucc) (w j))
    (seenV : w v∈visited (splaySeq t w j.castSucc) (w j)) : w u=w v := by
  rcases lt_trichotomy (w u) (w v) with h|h|h
  · exact False.elim (upper_block w bst has av uj up h seenV)
  · exact h
  · exact False.elim (upper_block w bst has av vj vp h seenU)

theorem past_lower_safe (w : Fin m→α) (av : Avoid231 w) (distinct : Function.Injective w)
    {u j k : Fin m} (old : u < j) (current : j ≤ k) (lower : w u < w j) : w u < w k := by
  rcases eq_or_lt_of_le current with rfl|jk
  · exact lower
  · by_contra h
    have same := distinct.ne (ne_of_gt (old.trans jk))
    exact av u j k old jk (lt_of_le_of_ne (le_of_not_gt h) same) lower

#print axioms unique_past_upper
#print axioms past_lower_safe
end SplayTraversal.Physical
