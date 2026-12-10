module
public import SplayTraversal.Hits
public import AlgoLib.DataStructures.SplayTree.Complexity

/-! First entry, the frozen period, and the exact cost along the original
pinned ordinary Splay sequence. This section allows any successful query
word, including repeated names. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {α : Type} [LinearOrder α] {m : Nat}

theorem seq_keys (t : BinaryTree α) (w : Fin m→α) (i : Fin (m+1)) :
    (splaySeq t w i).toKeyList=t.toKeyList := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [splaySeq_succ,toKeyList_splay,ih]

theorem seq_bst {t : BinaryTree α} (bst : t.IsBST) (w : Fin m→α) (i : Fin (m+1)) :
    (splaySeq t w i).IsBST := IsBST_of_toKeyList_eq (seq_keys t w i) bst

theorem seq_member {t : BinaryTree α} {x : α} (member : x∈t) (w : Fin m→α) (i : Fin (m+1)) :
    x∈splaySeq t w i := mem_iff_mem_toKeyList.mpr (by rw [seq_keys]; exact mem_iff_mem_toKeyList.mp member)

theorem seq_frozen {t b : BinaryTree α} (w : Fin m→α) (bst : t.IsBST) (has : ∀j,w j∈t)
    (s i : Fin (m+1)) (order : s ≤ i) (whole : WholeSubtree b (splaySeq t w s))
    (exterior : ∀j : Fin m,s.val ≤ j.val → j.val < i.val → w j∉b) :
    WholeSubtree b (splaySeq t w i) := by
  induction i using Fin.induction with
  | zero =>
    have eq : s=0 := Fin.ext (by simpa using order)
    rwa [←eq]
  | succ i ih =>
    by_cases h : s=i.succ
    · rwa [←h]
    · have prev : s ≤ i.castSucc := by
        have lt := lt_of_le_of_ne order h
        change s.val < i.val+1 at lt
        exact Nat.lt_succ_iff.mp lt
      rw [splaySeq_succ]
      apply ordinary_frozen (seq_bst bst _ _) (seq_member (has i) _ _)
        (ih prev (fun j sj ji=>exterior j sj (by exact ji.trans (Nat.lt_succ_self i.val))))
      exact exterior i prev (Nat.lt_succ_self i.val)

theorem seq_hit_root_iff {t : BinaryTree α} (w : Fin m→α) (bst : t.IsBST) (has : ∀j,w j∈t)
    {z : α} {a b : BinaryTree α} (s : Fin (m+1)) (i : Fin m) (order : s ≤ i.castSucc)
    (whole : WholeSubtree (.node z a b) (splaySeq t w s))
    (exterior : ∀j : Fin m,s.val ≤ j.val → j.val < i.val → w j∉(.node z a b : BinaryTree α)) :
    z∈visited (splaySeq t w i.castSucc) (w i) ↔ w i∈(.node z a b : BinaryTree α) :=
  hit_root_iff (seq_bst bst _ _) (seq_member (has i) _ _) (seq_frozen w bst has s i.castSucc order whole exterior)

theorem native_cost {x : α} {t : BinaryTree α} (bst : t.IsBST) (has : x∈t) :
    splay.cost t x + 1 = ((visited t x).length : ℝ) := by
  obtain ⟨l,r,atX⟩:=descend_contains' t x bst has
  rw [visited_native bst has]
  rcases h : descend t x with ⟨s,fs⟩
  rw [h] at atX
  change s=.node x l r at atX
  subst s
  simp [splay.cost,h]

theorem seq_cost {t : BinaryTree α} (w : Fin m→α) (bst : t.IsBST) (has : ∀j,w j∈t) :
    splay.sequence_cost t w + m =
      ∑i : Fin m, ((visited (splaySeq t w i.castSucc) (w i)).length : ℝ) := by
  have e (i : Fin m) := native_cost (seq_bst bst w i.castSucc) (seq_member (has i) w i.castSucc)
  simp_rw [←e]
  simp [splay.sequence_cost,Finset.sum_add_distrib]

#print axioms seq_hit_root_iff
#print axioms seq_cost
end SplayTraversal.Physical
