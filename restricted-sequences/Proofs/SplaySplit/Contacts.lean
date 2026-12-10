import SplaySplit.BranchTrace

/-! Successive native contacts on a destructive split branch. A missed
key keeps its literal cone, even though the surrounding component shrinks.
A preceding winning source is one of the two current boundary pivots. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Physical.Transfer Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def Seen (i : Fin n) (y : Nat) : Prop := y ∈ visited (H.tree i.castSucc) (H.query i)
def Lost (i : Fin n) (y : Nat) : Prop := y ∈ Date.losses (descend (H.tree i.castSucc) (H.query i)).2

structure Contact (i j : Fin n) (y : Nat) : Prop where
  lt : i < j
  first : H.Seen i y
  second : H.Seen j y
  missed : ∀ k : Fin n, i < k → k < j → ¬H.Seen k y

def WallBelow (i j : Fin n) : Prop := H.query i < H.query j ∧
  ∀ k : Fin n, k < j → H.query i < H.query k → H.query k < H.query j → False

def WallAbove (i j : Fin n) : Prop := H.query j < H.query i ∧
  ∀ k : Fin n, k < j → H.query j < H.query k → H.query k < H.query i → False

theorem self_seen (i : Fin n) : H.Seen i (H.query i) := by
  unfold Seen
  rw [visited_native (H.bst i.castSucc) (H.present i)]
  simp

variable {H}

theorem Contact.frozen {i j : Fin n} {y : Nat} (c : H.Contact i j y)
    (s : Fin (n + 1)) (lower : i.succ ≤ s) (upper : s ≤ j.castSucc) :
    cone (H.tree s) y = cone (splay (H.tree i.castSucc) (H.query i)) y := by
  have alive (s : Fin (n + 1)) (time : s ≤ j.castSucc) : y ∈ H.tree s :=
    H.keys_antitone y time (visited_mem c.second)
  induction s using Fin.induction with
  | zero => have impossible : i.val + 1 ≤ 0 := lower; omega
  | succ k ih =>
    rcases lower.eq_or_lt with same | later
    · have ik : i = k := Fin.succ_injective _ same
      subst k
      exact retained_cone (IsBST_splay _ _ (H.bst i.castSucc)) (H.whole_step i) (alive i.succ upper)
    · have previous : i.succ ≤ k.castSucc := show i.val + 1 ≤ k.val from Nat.le_of_lt_succ later
      have grow : k.castSucc ≤ k.succ := Nat.le_succ _
      have old := ih previous (grow.trans upper)
      have miss := c.missed k (show i < k from previous) (show k < j from upper)
      exact ((retained_cone (IsBST_splay _ _ (H.bst k.castSucc)) (H.whole_step k) (alive k.succ upper)).trans
        (cone_after_miss (H.bst k.castSucc) (H.present k) (alive k.castSucc (grow.trans upper)) miss)).trans old

theorem Contact.no_other {i j k : Fin n} {y z : Nat} (c : H.Contact i j y)
    (ik : i < k) (kj : k < j) (inside : z ∈ cone (splay (H.tree i.castSucc) (H.query i)) y) :
    ¬H.Seen k z := by
  have member := H.keys_antitone y (show k.castSucc ≤ j.castSucc from kj.le) (visited_mem c.second)
  have frozen := c.frozen k.castSucc ik kj.le
  have ycone : WholeSubtree (cone (H.tree k.castSucc) y) (H.tree k.castSucc) := by
    obtain ⟨l, r, eq, sub⟩ := cone_whole (H.bst k.castSucc) member
    exact eq.symm ▸ sub
  apply missed_keys (H.bst k.castSucc) (H.present k) ycone _ (frozen.symm ▸ inside)
  intro source
  exact c.missed k ik kj ((cone_hit (H.bst k.castSucc) (H.present k) member).2 source)

theorem Contact.winner_wall {i j : Fin n} {y : Nat} (c : H.Contact i j y)
    (winner : ¬H.Lost i y) : H.WallBelow i j ∨ H.WallAbove i j := by
  have yj : y ∈ H.tree j.castSucc := visited_mem c.second
  have yi := H.keys_antitone y (show i.castSucc ≤ j.castSucc from c.lt.le) yj
  have ne : y ≠ H.query i := by
    intro eq
    rcases H.old_cut i j.castSucc c.lt with below | above
    · have strict := below _ yj; omega
    · have strict := above _ yj; omega
  obtain ⟨l, r, sub, toRight, toLeft⟩ := winner_interval (H.bst i.castSucc) (H.present i) c.first ne winner
  have focus : cone (splay (H.tree i.castSucc) (H.query i)) y = .node y l r :=
    Date.focus_eq (IsBST_splay _ _ (H.bst i.castSucc)) sub
  have sources (k : Fin n) (time : i ≤ k) : H.query k ∈ H.tree i.castSucc :=
    H.keys_antitone _ (show i.castSucc ≤ k.castSucc from time) (H.present k)
  have different : H.query i ≠ H.query j := H.injective.ne c.lt.ne
  rcases lt_or_gt_of_ne different with low | high
  · left
    refine ⟨low, ?_⟩
    intro k kj ik kJ
    rcases lt_trichotomy k i with before | same | later
    · have now := sources j c.lt.le
      rcases H.old_cut k i.castSucc before with below | above
      · have impossible := below _ now; omega
      · have impossible := above _ (H.present i); omega
    · subst k; omega
    · have ky : H.query k < y := by
        rcases H.old_cut k j.castSucc kj with below | above
        · have impossible := below _ (H.present j); omega
        · exact above _ yj
      have inCone : H.query k ∈ cone (splay (H.tree i.castSucc) (H.query i)) y := by
        rw [focus]
        exact toRight _ (sources k later.le) ik ky.le
      exact c.no_other later kj inCone (H.self_seen k)
  · right
    refine ⟨high, ?_⟩
    intro k kj Jk ki
    rcases lt_trichotomy k i with before | same | later
    · have now := sources j c.lt.le
      rcases H.old_cut k i.castSucc before with below | above
      · have impossible := below _ (H.present i); omega
      · have impossible := above _ now; omega
    · subst k; omega
    · have yk : y < H.query k := by
        rcases H.old_cut k j.castSucc kj with below | above
        · exact below _ yj
        · have impossible := above _ (H.present j); omega
      have inCone : H.query k ∈ cone (splay (H.tree i.castSucc) (H.query i)) y := by
        rw [focus]
        exact toLeft _ (sources k later.le) yk.le ki
      exact c.no_other later kj inCone (H.self_seen k)

end BranchTrace
end
end SplaySplit
#print axioms SplaySplit.BranchTrace.Contact.frozen
#print axioms SplaySplit.BranchTrace.Contact.winner_wall
