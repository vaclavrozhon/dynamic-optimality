import SplayTraversal.DateRays
import SplayTraversal.DateWalk

/-! Literal correspondence of a physical frame's bit with the ray on
which the old-date strict record is justified. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Counting Finset
noncomputable section

theorem cells_with_source {T : BinaryTree Nat} {x : Nat} (h : Height)
    (bst : T.IsBST) (has : x∈T) :
    cells h T x++[(h x,false)] = (visited T x).map (rayCode h x) := by
  induction T with
  | nil => exact (not_mem_nil _ has).elim
  | node k l r il ir =>
    rcases mem_node_iff.1 has with rfl|left|right
    · simp [cells,descend_node_eq,visited,rayCode]
    · have low:=lt_of_IsBST_left _ _ _ bst left
      simpa [cells,descend_node_lt low,visited,low,low.ne,rayCode,not_lt_of_gt low] using
        congrArg (List.cons (h k,false)) (il (IsBST_left_of_IsBST bst) left)
    · have high:=gt_of_IsBST_right _ _ _ bst right
      simpa [cells,descend_node_gt high,visited,high.ne',not_lt_of_ge high.le,rayCode,high] using
        congrArg (List.cons (h k,true)) (ir (IsBST_right_of_IsBST bst) right)

theorem cells_hot_set {T : BinaryTree Nat} {x : Nat} (h : Height) (bst : T.IsBST) (has : x∈T) :
    ((cells h T x).filter (fun c=>decide (h x<c.1))).toFinset=signedDates h T x := by
  let src:Cell:=(h x,false)
  have eq:=cells_with_source h bst has
  have full:((cells h T x++[src]).filter (fun c=>decide (h x<c.1))).toFinset =
      ((cells h T x).filter (fun c=>decide (h x<c.1))).toFinset:=by simp [src]
  rw [←full,show src=(h x,false) from rfl,eq]
  ext c
  simp only [List.mem_toFinset,List.mem_filter,List.mem_map,signedDates,mem_image,mem_filter,
    List.mem_toFinset,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y,row,rfl⟩,hot⟩;exact ⟨y,⟨row,hot⟩,rfl⟩
  · rintro ⟨y,⟨row,hot⟩,rfl⟩;exact ⟨⟨y,row,rfl⟩,hot⟩

theorem cell_dates_with_source {T : BinaryTree Nat} {x : Nat} (h : Height) (bst : T.IsBST) (has : x∈T) :
    insert (h x) (dateSet (cells h T x))=((visited T x).map h).toFinset := by
  have eq:=congrArg (fun w : List Cell=>(w.map Prod.fst).toFinset) (cells_with_source h bst has)
  simpa [dateSet,List.map_map,Function.comp_def,rayCode,Finset.union_comm] using eq

theorem cell_above_source {T : BinaryTree Nat} {x : Nat} {h : Height} (bst : T.IsBST)
    (heap : Heap h T) (has : x∈T) (c : Cell) (cm : c∈cells h T x) : h x≤c.1 := by
  have all:=List.mem_append_left [(h x,false)] cm
  rw [cells_with_source h bst has] at all
  obtain ⟨y,row,rfl⟩:=List.mem_map.1 all
  exact seen_dominates bst heap has row x has (min_le_left ..) (le_max_left ..)

end
#print axioms cells_hot_set
end SplayTraversal.Physical.Date
