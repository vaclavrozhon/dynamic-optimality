module
public import SplayTraversal.Frozen

/-! The exact top-down visited list of the pinned ordinary Splay tree and
the first hit of an intact rooted subtree. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {α : Type} [LinearOrder α]

def visited : BinaryTree α → α → List α
  | .nil, _ => []
  | .node k l r, q =>
    if q=k then [k] else k :: if q<k then visited l q else visited r q

theorem visited_mem {q z : α} {t : BinaryTree α} (hit : z∈visited t q) : z∈t := by
  induction t with
  | nil => simp [visited] at hit
  | node k l r il ir =>
    by_cases eq : q=k
    · have same : z=k := by simpa [visited,eq] using hit
      rw [same]; exact Mem.here
    · by_cases dir : q<k
      · simp [visited,eq,dir] at hit
        exact hit.elim (fun h=>h ▸ Mem.here) (fun h=>mem_node_iff.mpr (.inr (.inl (il h))))
      · simp [visited,eq,dir] at hit
        exact hit.elim (fun h=>h ▸ Mem.here) (fun h=>mem_node_iff.mpr (.inr (.inr (ir h))))

theorem visited_native {q : α} {t : BinaryTree α} (bst : t.IsBST) (has : q∈t) :
    visited t q=((descend t q).2.map Frame.key).reverse ++ [q] := by
  induction t with
  | nil => exact False.elim (not_mem_nil _ has)
  | node k l r il ir =>
    rcases mem_node_iff.mp has with eq|here|here
    · subst k; simp [visited,descend_node_eq]
    · have dir:=lt_of_IsBST_left _ _ _ bst here
      simp [visited,ne_of_lt dir,dir,descend_node_lt dir,il (IsBST_left_of_IsBST bst) here]
    · have dir:=gt_of_IsBST_right _ _ _ bst here
      simp [visited,ne_of_gt dir,not_lt_of_ge dir.le,descend_node_gt dir,ir (IsBST_right_of_IsBST bst) here]

theorem hit_root_iff {q z : α} {a b t : BinaryTree α} (bst : t.IsBST) (has : q∈t)
    (whole : WholeSubtree (.node z a b) t) : z∈visited t q ↔ q∈(.node z a b : BinaryTree α) := by
  induction whole with
  | root => simp [visited,has,ite_self, apply_ite (fun (v : List α)=>z∈v)]
  | @left k l r whole ih =>
    have zl : z∈l := whole.key_mem Mem.here
    have zlt:=lt_of_IsBST_left _ _ _ bst zl
    rcases mem_node_iff.mp has with eq|inL|inR
    · subst k
      have noIn : q∉(.node z a b : BinaryTree α) := fun h=> (lt_irrefl _) (lt_of_IsBST_left _ _ _ bst (whole.key_mem h))
      exact iff_of_false (by simpa [visited] using (zlt.ne : z≠q)) noIn
    · have dir:=lt_of_IsBST_left _ _ _ bst inL
      simpa [visited,dir.ne,dir,zlt.ne] using ih (IsBST_left_of_IsBST bst) inL
    · have dir:=gt_of_IsBST_right _ _ _ bst inR
      have noHit : z∉visited r q := fun h=> (not_lt_of_ge zlt.le) (gt_of_IsBST_right _ _ _ bst (visited_mem h))
      have noIn : q∉(.node z a b : BinaryTree α) := fun h=> (not_lt_of_ge dir.le) (lt_of_IsBST_left _ _ _ bst (whole.key_mem h))
      simp [visited,ne_of_gt dir,not_lt_of_ge dir.le,zlt.ne,noHit,noIn]
  | @right k l r whole ih =>
    have zr : z∈r := whole.key_mem Mem.here
    have zgt:=gt_of_IsBST_right _ _ _ bst zr
    rcases mem_node_iff.mp has with eq|inL|inR
    · subst k
      have noIn : q∉(.node z a b : BinaryTree α) := fun h=> (lt_irrefl _) (gt_of_IsBST_right _ _ _ bst (whole.key_mem h))
      exact iff_of_false (by simpa [visited] using (ne_of_gt zgt : z≠q)) noIn
    · have dir:=lt_of_IsBST_left _ _ _ bst inL
      have noHit : z∉visited l q := fun h=> (not_lt_of_ge zgt.le) (lt_of_IsBST_left _ _ _ bst (visited_mem h))
      have noIn : q∉(.node z a b : BinaryTree α) := fun h=> (not_lt_of_ge dir.le) (gt_of_IsBST_right _ _ _ bst (whole.key_mem h))
      simp [visited,dir.ne,dir,ne_of_gt zgt,noHit,noIn]
    · have dir:=gt_of_IsBST_right _ _ _ bst inR
      simpa [visited,ne_of_gt dir,not_lt_of_ge dir.le,ne_of_gt zgt] using ih (IsBST_right_of_IsBST bst) inR

#print axioms hit_root_iff
#print axioms visited_native
end SplayTraversal.Physical
