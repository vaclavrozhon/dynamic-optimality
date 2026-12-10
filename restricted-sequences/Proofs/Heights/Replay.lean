import Reduction
/-! Exact equality of the cost of every future geometric Greedy endpoint
word from equivalent (possibly tied) weak Cartesian profiles. The two runs
may use unrelated increasing timestamps. -/
namespace DequeNormalization

open DequeHeights DequeReduction Ghosts

def joinShapes (s : Side) (xs : List (View Unit)) : View Unit :=
  (pack (orient s xs)).getD (.gap ())

theorem seen_join (s : Side) (t : Int) (xs : List Tree) :
    seen s (join t xs) = joinShapes s (xs.map (seen s)) := by
  cases xs with
  | nil => cases s <;> rfl
  | cons x xs =>
    have h := packed_seen_join s t (x::xs) (by simp)
    exact (congrArg (fun o => o.getD (.gap ())) h).symm

theorem same_parts (s : Side) {t u : Tree} (e : shape t = shape u) :
    (parts (turn s t)).map (seen s) = (parts (turn s u)).map (seen s) := by
  have ht := parts_seen s (turn s t)
  have hu := parts_seen s (turn s u)
  have eq₁ : seen s (turn s t) = shape t := by simp [seen]
  have eq₂ : seen s (turn s u) = shape u := by simp [seen]
  rw [eq₁, e] at ht
  rw [eq₂] at hu
  exact (ht.functional hu).2

theorem same_pop {t u : Tree} (s : Side) (a b : Int) (e : shape t = shape u) :
    shape (popAt s a t) = shape (popAt s b u) := by
  change seen s (join a (parts (turn s t))) = seen s (join b (parts (turn s u)))
  rw [seen_join, seen_join, same_parts s e]

theorem same_step {t u : Tree} (a b : Int) (op : Operation) (e : shape t = shape u) :
    shape (treeStep a op t) = shape (treeStep b op u) := by
  cases op with
  | pushL => simp [treeStep, pushLeft, shape, shapes, e]
  | pushR => simp [treeStep, pushRight, shape, shapes, e]
  | popL => exact same_pop .left a b e
  | popR => exact same_pop .right a b e

theorem same_cost {t u : Tree} (op : Operation) (e : shape t = shape u) :
    treeCost op t = treeCost op u := by
  cases op with
  | pushL | pushR => rfl
  | popL => simpa [treeCost, turn] using congrArg List.length (same_parts .left e)
  | popR => simpa [treeCost, turn] using congrArg List.length (same_parts .right e)

/-- Two physical clock assignments to exactly the same list of endpoints. -/
abbrev Clocks := List (Int × Int × Operation)
def firstClock (w : Clocks) : Program := w.map (fun (a,_,op) => (a,op))
def secondClock (w : Clocks) : Program := w.map (fun (_,b,op) => (b,op))

theorem same_run (w : Clocks) {t u : Tree} (e : shape t = shape u) :
    treeRunCost t (firstClock w) = treeRunCost u (secondClock w) ∧
    shape (treeRun t (firstClock w)) = shape (treeRun u (secondClock w)) := by
  induction w generalizing t u with
  | nil => exact ⟨rfl,e⟩
  | cons row rest ih =>
    obtain ⟨a,b,op⟩ := row
    obtain ⟨cost, endShape⟩ := ih (same_step a b op e)
    refine ⟨?_, endShape⟩
    change treeCost op t + treeRunCost (treeStep a op t) (firstClock rest) =
      treeCost op u + treeRunCost (treeStep b op u) (secondClock rest)
    rw [same_cost op e, cost]

/-- Complete height-profile replay. The initial timestamps may have unrelated
ties below a greater barrier. The hypothesis compares only the unlabelled
weak Cartesian shape. The conclusion counts the actual visited keys. -/
theorem height_replay (xs ys : List Int) (w : Clocks)
    (shapeEq : shape (build xs) = shape (build ys))
    (freshX : Fresh xs (firstClock w)) (freshY : Fresh ys (secondClock w)) :
    heightRunCost xs (firstClock w) = heightRunCost ys (secondClock w) := by
  rw [canonical_cost_run xs _ freshX, canonical_cost_run ys _ freshY]
  exact (same_run w shapeEq).1

end DequeNormalization
#print axioms DequeNormalization.height_replay
