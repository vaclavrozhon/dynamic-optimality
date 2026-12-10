import SplayTraversal.MixedLedgerDefs
import SplayLaminar.Fresh
import SplayTraversal.LossWinner

/-! Empty child sides of a locally oriented DFS. If an outer frame wins,
all intermediate names lie in its inward child on the post-splay tree.
That child is a whole subtree strictly between the source and the frame.
If no later request lies in that interval, all its names retire at once. -/
namespace SplayTraversal.Physical.Mixed
open SplayTree BinaryTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem root_bounds {x z k : Nat} {a b l r : BinaryTree Nat}
    (bst : (.node x a b : BinaryTree Nat).IsBST)
    (sub : WholeSubtree (.node z l r) (.node x a b)) (km : k ∈ (.node z l r : BinaryTree Nat)) :
    (x < z → x < k) ∧ (z < x → k < x) := by
  cases sub with
  | root => omega
  | left h =>
    have := lt_of_IsBST_left _ _ _ bst (h.key_mem (.here : z ∈ (.node z l r : BinaryTree Nat)))
    have := lt_of_IsBST_left _ _ _ bst (h.key_mem km)
    omega
  | right h =>
    have := gt_of_IsBST_right _ _ _ bst (h.key_mem (.here : z ∈ (.node z l r : BinaryTree Nat)))
    have := gt_of_IsBST_right _ _ _ bst (h.key_mem km)
    omega

private theorem inward_child {T : BinaryTree Nat} {x y z : Nat} (bst : T.IsBST)
    (has : x ∈ T) (ym : y ∈ T) (seen : z ∈ visited T x)
    (won : z ∉ Date.losses (descend T x).2)
    (between : (x < y ∧ y < z) ∨ (z < y ∧ y < x)) :
    ∃ B, WholeSubtree B (splay T x) ∧ y ∈ B ∧
      ∀ k ∈ B, (x < k ∧ k < z) ∨ (z < k ∧ k < x) := by
  obtain ⟨l,r,sub,greater,smaller⟩ :=
    Transfer.winner_interval bst has seen (by omega) won
  obtain ⟨a,b,root⟩ := splay_root_of_contains' T x bst has
  have post := IsBST_splay T x bst
  have inner := subtree_bst post sub
  have outer := root ▸ sub
  have ordered := root ▸ post
  rcases between with ⟨xy,yz⟩ | ⟨zy,yx⟩
  · have inL : y ∈ l := by
      rcases mem_node_iff.mp (greater y ym xy yz.le) with eq | h | h
      · omega
      · exact h
      · have := gt_of_IsBST_right _ _ _ inner h
        omega
    refine ⟨l,SplayLaminar.Preorder.trans_whole (WholeSubtree.left .root) sub,inL,?_⟩
    intro k km
    have m : k ∈ (.node z l r : BinaryTree Nat) := mem_node_iff.mpr (.inr (.inl km))
    exact Or.inl ⟨(root_bounds ordered outer m).1 (xy.trans yz), lt_of_IsBST_left _ _ _ inner km⟩
  · have inR : y ∈ r := by
      rcases mem_node_iff.mp (smaller y ym zy.le yx) with eq | h | h
      · omega
      · have := lt_of_IsBST_left _ _ _ inner h
        omega
      · exact h
    refine ⟨r,SplayLaminar.Preorder.trans_whole (WholeSubtree.right .root) sub,inR,?_⟩
    intro k km
    have m : k ∈ (.node z l r : BinaryTree Nat) := mem_node_iff.mpr (.inr (.inr km))
    exact Or.inr ⟨gt_of_IsBST_right _ _ _ inner km, (root_bounds ordered outer m).2 (zy.trans yx)⟩

theorem interior_terminal {n : Nat} {t : BinaryTree Nat} {w : Fin n → Nat}
    (bst : t.IsBST) (has : ∀ j, w j ∈ t) {i : Fin n} {y z : Nat}
    (seen : y ∈ path t w i) (outer : z ∈ path t w i) (won : z ∉ loss t w i)
    (inside : (w i < y ∧ y < z) ∨ (z < y ∧ y < w i))
    (sealedSide : ∀ j, i < j → ¬ ((w i < w j ∧ w j < z) ∨ (z < w j ∧ w j < w i))) :
    y ∈ terminal t w i := by
  obtain ⟨B,sub,ym,region⟩ := inward_child (seq_bst bst w i.castSucc)
    (seq_member (has i) w i.castSucc) (visited_mem seen) outer won inside
  have start : WholeSubtree B (splaySeq t w i.succ) := by
    rw [splaySeq_succ]
    exact sub
  have outside (j : Fin n) (later : i < j) : w j ∉ B :=
    fun member => sealedSide j later (region _ member)
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr seen,?_⟩
  intro j later
  have frozen := seq_frozen w bst has i.succ j.castSucc (show i.val+1 ≤ j.val from later)
    start (fun k ik _ => outside k (show i.val < k.val from ik))
  exact SplayLaminar.Preorder.no_hit_whole (seq_bst bst w j.castSucc)
    (seq_member (has j) w j.castSucc) frozen (outside j later) ym

theorem empty_winners {n : Nat} {t : BinaryTree Nat} {w : Fin n → Nat}
    (bst : t.IsBST) (has : ∀ j, w j ∈ t) (cal : Calendar t w) (i : Fin n)
    (d : Dir) (absent : cal.child d i = none) :
    ((winners t w i d (cal.lo i) (cal.hi i)) \ terminal t w i).card ≤ 1 := by
  let S := (winners t w i d (cal.lo i) (cal.hi i)) \ terminal t w i
  have data {y : Nat} (m : y ∈ S) : y ∈ path t w i ∧
      outside d (cal.lo i) (cal.hi i) y ∧ y ∉ loss t w i ∧ y ∉ terminal t w i := by
    obtain ⟨win,last⟩ := mem_sdiff.mp m
    obtain ⟨hit,edge,safe⟩ := mem_filter.mp win
    exact ⟨List.mem_toFinset.mp hit,edge,safe,last⟩
  have ordered {a b : Nat} (am : a ∈ S) (bm : b ∈ S) (ab : a < b) : False := by
    obtain ⟨ha,ea,wa,ta⟩ := data am
    obtain ⟨hb,eb,wb,tb⟩ := data bm
    have bound := cal.bounds i
    cases d with
    | L =>
      change b < cal.lo i at eb
      apply tb (interior_terminal bst has hb ha wa (Or.inr ⟨ab,eb.trans_le bound.1⟩) ?_)
      intro j ij between
      have ax : a < w i := ab.trans (eb.trans_le bound.1)
      have down : w j < w i := by omega
      have := cal.separatesLow i j ij (cal.left_absent i absent j ij down) a ha
      omega
    | R =>
      change cal.hi i < a at ea
      apply ta (interior_terminal bst has ha hb wb (Or.inl ⟨bound.2.trans_lt ea,ab⟩) ?_)
      intro j ij between
      have xb : w i < b := (bound.2.trans_lt ea).trans ab
      have up : w i < w j := by omega
      have := cal.separatesHigh i j ij (cal.right_absent i absent j ij up) b hb
      omega
  apply card_le_one.mpr
  intro a am b bm
  exact le_antisymm (le_of_not_gt (ordered bm am)) (le_of_not_gt (ordered am bm))

end
end SplayTraversal.Physical.Mixed
#print axioms SplayTraversal.Physical.Mixed.empty_winners
