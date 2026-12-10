import SplaySplit.MarkedSingles
import SplayTraversal.FringeBadSet

/-! Physical winning certificates along a true destructive split branch.
Discarding keys only restricts the certificate's quantified key set.
Untouched surviving names retain their literal subtrees. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Physical.Transfer SplayTraversal.Fringe Finset
noncomputable section

/-- Restrict a literal covering subtree to a retained complete component. -/
theorem restrict_cover {T U : Tree} {y u : Nat} (bst : T.IsBST)
    (sub : WholeSubtree U T) (ym : y ∈ U) (c : Covered T y u) :
    Nonempty (Covered U y u) := by
  obtain ⟨a, b, branch⟩ := exists_original_branch ym
  have eq : (.node y a b : Tree) = .node y c.l c.r :=
    (Date.focus_eq (subtree_bst bst sub) branch).symm.trans
      ((retained_cone bst sub ym).trans (Date.focus_eq bst c.whole))
  obtain ⟨_, left, right⟩ := BinaryTree.node.inj eq
  have correct : WholeSubtree (.node y c.l c.r) U := by
    simpa [left, right] using branch
  exact ⟨⟨c.l, c.r, correct, fun v vm bet => c.covers v (sub.key_mem vm) bet⟩⟩

theorem carry_cover {T U : Tree} {x y u : Nat} (bst : T.IsBST) (has : x ∈ T)
    (sub : WholeSubtree U (splay T x)) (ym : y ∈ U) (c : Covered T y u)
    (miss : y ∉ visited T x) : Nonempty (Covered U y u) := by
  have outside : x ∉ (.node y c.l c.r : Tree) :=
    fun member => miss ((hit_root_iff bst has c.whole).2 member)
  have whole := ordinary_frozen bst has c.whole outside
  let after : Covered (splay T x) y u :=
    ⟨c.l, c.r, whole, fun v vm bet => c.covers v (Date.next_member.1 vm) bet⟩
  exact restrict_cover (IsBST_splay T x bst) sub ym after

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def markedAt (s : Fin (n + 1)) (lo hi y : Nat) : Prop :=
  ∃ u : Fin n, u.val < s.val ∧ (H.query u < lo ∨ hi < H.query u) ∧
    Nonempty (Covered (H.tree s) y (H.query u))

theorem cut_marked {i : Fin n} {lo hi y : Nat}
    (marked : H.markedAt i.castSucc lo hi y) : CutMarked (H.tree i.castSucc) lo hi y := by
  obtain ⟨u, ui, out, cert⟩ := marked
  exact ⟨H.query u, out, H.old_cut u i.castSucc ui, cert⟩

theorem carry_mark {i : Fin n} {lo hi y : Nat}
    (marked : H.markedAt i.castSucc lo hi y) (ym : y ∈ H.tree i.succ)
    (miss : y ∉ visited (H.tree i.castSucc) (H.query i)) :
    H.markedAt i.succ lo hi y := by
  obtain ⟨u, ui, out, ⟨cert⟩⟩ := marked
  exact ⟨u, ui.trans (Nat.lt_succ_self _), out,
    carry_cover (H.bst i.castSucc) (H.present i) (H.whole_step i) ym cert miss⟩

theorem now_mark {i : Fin n} {lo hi y : Nat} (out : H.query i < lo ∨ hi < H.query i)
    (ym : y ∈ H.tree i.succ)
    (fresh : NewlyMarked (descend (H.tree i.castSucc) (H.query i)).2 y) :
    H.markedAt i.succ lo hi y := by
  obtain ⟨d, h⟩ := fresh
  obtain ⟨cert⟩ := fresh_cover (H.bst i.castSucc) (H.present i) d h
  exact ⟨i, Nat.lt_succ_self _, out,
    restrict_cover (IsBST_splay _ _ (H.bst i.castSucc)) (H.whole_step i) ym cert⟩

theorem mark_weaken {s : Fin (n + 1)} {lo lo' hi y : Nat} (low : lo ≤ lo')
    (marked : H.markedAt s lo hi y) : H.markedAt s lo' hi y := by
  obtain ⟨u, ui, out, cert⟩ := marked
  exact ⟨u, ui, out.imp (fun less => less.trans_le low) id, cert⟩

/-- The local three-single bound with certificates from the actual
destructive branch, at every date and for arbitrary interval endpoints. -/
theorem marked_singles {i : Fin n} {lo hi : Nat}
    (out : H.query i < lo ∨ hi < H.query i) (E : Finset Nat)
    (seen : ∀ y ∈ E, y ∈ hitsIn lo hi (H.tree i.castSucc) (H.query i))
    (marked : ∀ y ∈ E, H.markedAt i.castSucc lo hi y)
    (single : ∀ y ∈ E, (y, .single) ∈ frameTape lo hi
      (descend (H.tree i.castSucc) (H.query i)).2) : E.card ≤ 3 :=
  cut_marked_singles (H.bst i.castSucc) (H.present i) out E seen
    (fun y ym => H.cut_marked (marked y ym)) single

end BranchTrace
end
end SplaySplit
#print axioms SplaySplit.restrict_cover
#print axioms SplaySplit.BranchTrace.carry_mark
#print axioms SplaySplit.BranchTrace.now_mark
#print axioms SplaySplit.BranchTrace.marked_singles
