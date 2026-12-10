import SplaySplit.PerturbedTrackedRun
import SplaySplit.PerturbedContactLog

/-! Disjoint physical component dictionaries make their inherited last
losing-frame bits agree with one chronological global update function. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section

def Apart (c d : TrackedComponent) : Prop := ∀ y ∈ c.tree, y ∈ d.tree → False
def Separated (F : List TrackedComponent) : Prop := F.Pairwise Apart
def FlagsAgree (F : List TrackedComponent) (flag : Nat → Bool) : Prop :=
  ∀ c ∈ F, ∀ y ∈ c.tree, c.flag y = flag y

theorem Apart.symm {c d : TrackedComponent} (apart : Apart c d) : Apart d c :=
  fun y yd yc => apart y yc yd

theorem cut_member {c : TrackedComponent} (side : Bool) (x date : Nat) (p : Packing Nat) (l r : BinaryTree Nat)
    (positive fresh has path shape) {y : Nat}
    (member : y ∈ (c.cut side x date p l r positive fresh has path shape).tree) : y ∈ c.tree := by
  rw [c.cut_tree] at member
  apply (p.finish_member path).1
  rw [shape]
  cases side
  · exact .left member
  · exact .right member

theorem separated_step {F rest : List TrackedComponent} {c : TrackedComponent}
    (separate : Separated F) (choose : F.Perm (c :: rest))
    (x date : Nat) (p : Packing Nat) (l r : BinaryTree Nat) (positive fresh has path shape) :
    Separated (c.cut false x date p l r positive fresh has path shape ::
      c.cut true x date p l r positive fresh has path shape :: rest) := by
  have picked : (c :: rest).Pairwise Apart := (choose.pairwise_iff Apart.symm).1 separate
  obtain ⟨others, tail⟩ := List.pairwise_cons.1 picked
  have childApart (side : Bool) (d : TrackedComponent) (dm : d ∈ rest) :
      Apart (c.cut side x date p l r positive fresh has path shape) d := by
    intro y yc yd
    exact others d dm y (cut_member side x date p l r positive fresh has path shape yc) yd
  apply List.pairwise_cons.2
  constructor
  · intro d dm
    rcases List.mem_cons.1 dm with atRight | remaining
    · subst d
      intro y yl yr
      rw [c.cut_tree] at yl yr
      simp only [Bool.false_eq_true, ite_false, ite_true] at yl yr
      have ordered := p.finish_bst path c.bst
      rw [shape] at ordered
      have small := lt_of_IsBST_left _ _ _ ordered yl
      have large := gt_of_IsBST_right _ _ _ ordered yr
      omega
    · exact childApart false d remaining
  · exact List.pairwise_cons.2 ⟨fun d dm => childApart true d dm, tail⟩

theorem flags_agree_step {F rest : List TrackedComponent} {c : TrackedComponent} {flag : Nat → Bool}
    (separate : Separated F) (agree : FlagsAgree F flag) (choose : F.Perm (c :: rest))
    (x date : Nat) (p : Packing Nat) (l r : BinaryTree Nat) (positive fresh has path shape) :
    FlagsAgree (c.cut false x date p l r positive fresh has path shape ::
      c.cut true x date p l r positive fresh has path shape :: rest) (paintFlag flag p c.tree x) := by
  have picked : (c :: rest).Pairwise Apart := (choose.pairwise_iff Apart.symm).1 separate
  have others := (List.pairwise_cons.1 picked).1
  have cm : c ∈ F := choose.mem_iff.2 List.mem_cons_self
  have childAgree (side : Bool) :
      ∀ y ∈ (c.cut side x date p l r positive fresh has path shape).tree,
        (c.cut side x date p l r positive fresh has path shape).flag y = paintFlag flag p c.tree x y := by
    intro y ym
    rw [c.cut_flag]
    have old := agree c cm y (cut_member side x date p l r positive fresh has path shape ym)
    unfold paintFlag
    split
    · rfl
    · exact old
  intro d dm y ym
  rcases List.mem_cons.1 dm with atLeft | more
  · subst d
    exact childAgree false y ym
  rcases List.mem_cons.1 more with atRight | remaining
  · subst d
    exact childAgree true y ym
  · have original : d ∈ F := choose.mem_iff.2 (List.mem_cons_of_mem _ remaining)
    have missed : y ∉ visited c.tree x := fun seen => others d remaining y (visited_mem seen) ym
    rw [paintFlag, ite_eq_right missed]
    exact agree d original y ym

theorem lossVisits_congr {T : BinaryTree Nat} {a b : Nat → Bool} (x : Nat)
    (agree : ∀ y ∈ T, a y = b y) : lossVisits T a x = lossVisits T b x := by
  ext y
  simp only [lossVisits, mem_filter, List.mem_toFinset]
  constructor
  · intro ⟨seen, bit⟩
    exact ⟨seen, (agree y (visited_mem seen)).symm.trans bit⟩
  · intro ⟨seen, bit⟩
    exact ⟨seen, (agree y (visited_mem seen)).trans bit⟩

end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.separated_step
#print axioms SplaySplit.Perturbed.flags_agree_step
