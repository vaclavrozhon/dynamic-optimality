import Geometry.TraversalLossSites
import Geometry.TraversalRankShape
import Geometry.TraversalSchedule
import SplayLaminar.PublicTraversal
import SplayLaminar.SparseSkeleton

/-! The source tree and its preorder dates in the physical Greedy split
execution. The shared input-tree representation supplies no contact costs.
All marked sites in this file come from the strict-record Trace.Hit rule. -/
namespace DequeTraversal.Trace
open BinaryTree SplayTree SplayLaminar.Preorder SplayTraversal.Physical
noncomputable section
variable {n : Nat}

structure StaticSchedule (A : Trace n) (H : Execution) : Prop where
  dates : H.dates = n
  source : ∀ i : Fin H.dates, A.src i.val = H.word i
  subtree : ∀ {t y}, A.Hit t y → y ∈ (H.row t).tree

def forShape (T : DequeSplit.Tree) : Execution where
  input := T.rankShape 0
  initial := T.rankShape 0
  inputBST := T.rankShape_bst 0
  initialBST := T.rankShape_bst 0
  same _ := Iff.rfl

theorem forShape_dates (T : DequeSplit.Tree) : (forShape T).dates = T.size :=
  (SplayTraversal.Public.dates_eq (forShape T)).trans (T.rankShape_num 0)

theorem StaticSchedule.of_segment {T : DequeSplit.Tree} {A : Trace T.size}
    (seg : A.Segment 0 (T.preorder 0)) : StaticSchedule A (forShape T) := by
  let H := forShape T
  have dates : H.dates = T.size := forShape_dates T
  have word : List.ofFn H.word = T.preorder 0 :=
    (SplayTraversal.Public.true_word H).trans (T.rankShape_preorder 0)
  have src (i : Fin H.dates) : A.src i.val = H.word i := by
    have h : i.val < (T.preorder 0).length := (T.preorder_length 0 ▸ dates ▸ i.isLt)
    have row := seg i.val h
    simp only [Nat.zero_add] at row
    have e := congrArg (fun xs : List Nat => xs[i.val]?) word
    have inWord : i.val < (List.ofFn H.word).length := by simpa using i.isLt
    simp [List.getElem?_eq_getElem h, List.getElem?_eq_getElem inWord] at e
    exact row.trans e.symm
  refine ⟨dates,src,?_⟩
  intro t y hit
  let i : Fin H.dates := ⟨t,dates ▸ A.hit_time hit⟩
  have known : y ∈ H.input := (T.rankShape_mem 0 y).mpr ⟨Nat.zero_le _,by simpa using (A.hit_live hit).1⟩
  apply (H.requested_component_iff i known).mp
  constructor <;> intro u ui order
  · rw [← src u, ← src i] at order
    rw [← src u]
    by_contra! bad
    have inSpan := A.hit_reach hit (A.src u.val) (min_le_of_right_le bad) (order.le.trans (le_max_left ..))
    exact inSpan.2 u.val ui rfl
  · rw [← src u, ← src i] at order
    rw [← src u]
    by_contra! bad
    have inSpan := A.hit_reach hit (A.src u.val) ((min_le_left ..).trans order.le) (le_max_of_le_right bad)
    exact inSpan.2 u.val ui rfl

end
end DequeTraversal.Trace
