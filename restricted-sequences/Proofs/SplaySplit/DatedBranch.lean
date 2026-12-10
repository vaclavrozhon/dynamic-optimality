import SplaySplit.Append
import SplaySplit.WinnerMarks

/-! An actual split lineage with original global dates and the last
native losing-frame bit. Components inherit both functions when split.
Dates need only be positive here; validity of the actual clock heaps is
explicit, and will be preserved by the forest construction. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def lossBit (T : BinaryTree Nat) (x y : Nat) : Bool :=
  decide (y ∈ Date.losses (descend T x).2)

@[simp] theorem lossBit_true (T : BinaryTree Nat) (x y : Nat) :
    lossBit T x y = true ↔ y ∈ Date.losses (descend T x).2 := by
  simp [lossBit]

def paintFlag (flag : Nat → Bool) (T : BinaryTree Nat) (x y : Nat) : Bool :=
  if y ∈ visited T x then lossBit T x y else flag y

def firstHits (T : BinaryTree Nat) (h : Date.Height) (x : Nat) : Finset Nat :=
  (visited T x).toFinset.filter (fun y => h y ≤ 0)

def lossVisits (T : BinaryTree Nat) (flag : Nat → Bool) (x : Nat) : Finset Nat :=
  (visited T x).toFinset.filter (fun y => flag y = true)

structure DatedBranch (n : Nat) extends BranchTrace n where
  when : Fin n → Nat
  positive : ∀ i, 0 < when i
  clock : Fin (n + 1) → Date.Height
  flag : Fin (n + 1) → Nat → Bool
  initial_clock : clock 0 = Date.initial (tree 0)
  initial_flag : flag 0 = fun _ => false
  clock_step : ∀ i, clock i.succ = Date.paint (clock i.castSucc) (when i : Int) (tree i.castSucc) (query i)
  flag_step : ∀ i y, flag i.succ y = paintFlag (flag i.castSucc) (tree i.castSucc) (query i) y
  valid : ∀ s, Date.Valid (clock s) (tree s)

namespace DatedBranch
variable {n : Nat} (A : DatedBranch n)

theorem history_at (s : Fin (n + 1)) (y : Nat) :
    (A.clock s y = Date.initial (A.tree 0) y ∧ A.flag s y = false ∧
      ∀ i : Fin n, i.val < s.val → ¬A.toBranchTrace.Seen i y) ∨
    ∃ i : Fin n, i.val < s.val ∧ A.toBranchTrace.Seen i y ∧
      (∀ k : Fin n, i < k → k.val < s.val → ¬A.toBranchTrace.Seen k y) ∧
      A.clock s y = (A.when i : Int) ∧ A.flag s y = lossBit (A.tree i.castSucc) (A.query i) y := by
  induction s using Fin.induction with
  | zero =>
    left
    rw [A.initial_clock, A.initial_flag]
    exact ⟨rfl, rfl, by intro i old; simpa using old⟩
  | succ k ih =>
    by_cases seen : A.toBranchTrace.Seen k y
    · right
      refine ⟨k, Nat.lt_succ_self _, seen, ?_, ?_, ?_⟩
      · intro j kj js
        have later : k.val < j.val := kj
        change j.val < k.val + 1 at js
        omega
      · rw [A.clock_step]
        have hit : y ∈ visited (A.tree k.castSucc) (A.query k) := seen
        simp only [Date.paint, ite_eq_left hit]
      · rw [A.flag_step]
        have hit : y ∈ visited (A.tree k.castSucc) (A.query k) := seen
        simp only [paintFlag, ite_eq_left hit]
    · have stamp : A.clock k.succ y = A.clock k.castSucc y := by
        rw [A.clock_step]
        have missed : y ∉ visited (A.tree k.castSucc) (A.query k) := seen
        simp only [Date.paint, ite_eq_right missed]
      have bit : A.flag k.succ y = A.flag k.castSucc y := by
        rw [A.flag_step]
        have missed : y ∉ visited (A.tree k.castSucc) (A.query k) := seen
        simp only [paintFlag, ite_eq_right missed]
      have extend (skip : ∀ i : Fin n, i.val < k.val → ¬A.toBranchTrace.Seen i y) :
          ∀ i : Fin n, i.val < k.val + 1 → ¬A.toBranchTrace.Seen i y := by
        intro i old
        by_cases same : i = k
        · exact same ▸ seen
        · have neq : i.val ≠ k.val := fun eq => same (Fin.ext eq)
          exact skip i (by omega)
      rcases ih with initial | ⟨i, ik, old, missed, date, loss⟩
      · left
        exact ⟨stamp.trans initial.1, bit.trans initial.2.1, extend initial.2.2⟩
      · right
        refine ⟨i, by exact ik.trans (Nat.lt_succ_self _), old, ?_, stamp.trans date, bit.trans loss⟩
        intro j ij js
        by_cases same : j = k
        · exact same ▸ seen
        · have neq : j.val ≠ k.val := fun eq => same (Fin.ext eq)
          exact missed j ij (by
            change j.val < k.val + 1 at js
            change j.val < k.val
            omega)

def firstAt (j : Fin n) : Finset Nat :=
  firstHits (A.tree j.castSucc) (A.clock j.castSucc) (A.query j)

def losersAt (j : Fin n) : Finset Nat :=
  lossVisits (A.tree j.castSucc) (A.flag j.castSucc) (A.query j)

theorem row_marks (j : Fin n) :
    (Date.marks (A.clock j.castSucc) (A.tree j.castSucc) (A.query j)).card ≤
      (A.firstAt j).card + 4 + (A.losersAt j).card := by
  let H := A.toBranchTrace
  let winners := H.winnerMarks (A.clock j.castSucc) (fun i => (A.when i : Int)) j
  have cover : Date.marks (A.clock j.castSucc) (A.tree j.castSucc) (A.query j) ⊆
      (A.firstAt j ∪ winners) ∪ A.losersAt j := by
    intro y ym
    have seen : H.Seen j y := Date.strict_seen (H.bst j.castSucc)
      (Date.valid_heap (A.valid j.castSucc)) (H.present j) (mem_filter.1 ym).2
    rcases A.history_at j.castSucc y with initial | ⟨i, ij, old, missed, stamp, flag⟩
    · apply mem_union_left
      apply mem_union_left
      apply mem_filter.2
      refine ⟨List.mem_toFinset.2 seen, ?_⟩
      rw [initial.1]
      simp [Date.initial]
    · have contact : H.Contact i j y := ⟨ij, old, seen, missed⟩
      by_cases loss : H.Lost i y
      · apply mem_union_right
        apply mem_filter.2
        exact ⟨List.mem_toFinset.2 seen, flag.trans ((lossBit_true _ _ _).2 loss)⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ym, i, contact, loss, stamp⟩))
  have first := card_union_le (A.firstAt j) winners
  have second := card_union_le (A.firstAt j ∪ winners) (A.losersAt j)
  have total := card_le_card cover
  have four := H.four_winner_marks (A.clock j.castSucc) (fun i => (A.when i : Int)) j
  change winners.card ≤ 4 at four
  omega

end DatedBranch
end
end SplaySplit
#print axioms SplaySplit.DatedBranch.history_at
#print axioms SplaySplit.DatedBranch.row_marks
