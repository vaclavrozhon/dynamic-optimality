import SplayLaminar.MixedChildren
import SplayLaminar.RetainedTop

/-! The actual sibling-daughter calendar for an independently oriented preorder.
Every separator is a theorem about native bottom-up searches in the original dictionary. -/
namespace SplayLaminar.Mixed
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe SplayLaminar.Preorder Finset Classical
noncomputable section

namespace Execution
variable (H : Execution)

private theorem side_request {i j:Fin H.dates} (d:Dir) (m:H.word j∈side d (H.row i)) :
    WholeSubtree (H.row j).tree (side d (H.row i)) :=
  request_branch ((same_requests _ _).mem_iff.mp ((H.subtree_row_mem
    (trans_whole (side_whole d (H.row i)) (request_branch (H.row_mem i.isLt))) j).2 m))

private theorem separate_parents {i j k:Fin H.dates} {d e:Dir} (ij:i<j)
    (a:H.child d i=some k) (b:H.child e j=some k) : False := by
  have ka:=H.child_iff.mp a
  have kb:=H.child_iff.mp b
  have iChild : H.word k∈side d (H.row i) := ka ▸ request_key _
  have jChild : H.word k∈(H.row j).tree := (side_whole e _).key_mem (kb ▸ request_key _)
  have incl := (H.after ij j.isLt).2 _ ((side_whole d _).key_mem iChild) jChild
  have loc := incl.key_mem (request_key _)
  have out : H.word j∉side d (H.row i) := by rw [←ka,kb];exact side_excludes _ _ (H.row_order j)
  rcases mem_node_iff.mp loc with eq|l|r
  · exact ij.ne (H.word_injective eq.symm)
  · cases d with
    | L => exact out l
    | R => have inL:= (H.side_request (i:=i) .L l).key_mem jChild
           exact lt_asymm (lt_of_IsBST_left _ _ _ (H.row_order i) inL)
             (gt_of_IsBST_right _ _ _ (H.row_order i) iChild)
  · cases d with
    | R => exact out r
    | L => have inR:= (H.side_request (i:=i) .R r).key_mem jChild
           exact lt_asymm (lt_of_IsBST_left _ _ _ (H.row_order i) iChild)
             (gt_of_IsBST_right _ _ _ (H.row_order i) inR)

theorem child_unique {i j k:Fin H.dates} {d e:Dir} (a:H.child d i=some k) (b:H.child e j=some k) :
    d=e ∧ i=j := by
  rcases lt_trichotomy i j with ij|ij|ji
  · exact (H.separate_parents ij a b).elim
  · subst j
    refine ⟨?_,rfl⟩
    cases d <;> cases e
    · rfl
    · exact ((H.left_child_first a).2.1.asymm (H.right_child_first b).2.1).elim
    · exact ((H.right_child_first a).2.1.asymm (H.left_child_first b).2.1).elim
    · rfl
  · exact (H.separate_parents ji b a).elim

def subtreeKeys (i:Fin H.dates) := Retained.keys (H.row i).tree

theorem subtreeKeys_nonempty (i:Fin H.dates) : (H.subtreeKeys i).Nonempty :=
  ⟨_,Retained.keys_mem.2 (request_key _)⟩

def lo (i:Fin H.dates) := (H.subtreeKeys i).min' (H.subtreeKeys_nonempty i)
def hi (i:Fin H.dates) := (H.subtreeKeys i).max' (H.subtreeKeys_nonempty i)

theorem lo_mem (i:Fin H.dates) : H.lo i∈(H.row i).tree :=
  Retained.keys_mem.1 (Finset.min'_mem _ _)
theorem hi_mem (i:Fin H.dates) : H.hi i∈(H.row i).tree :=
  Retained.keys_mem.1 (Finset.max'_mem _ _)
theorem subtree_bounds (i:Fin H.dates) {y:Nat} (m:y∈(H.row i).tree) :
    H.lo i≤y ∧ y≤H.hi i :=
  ⟨Finset.min'_le _ _ (Retained.keys_mem.2 m),Finset.le_max' _ _ (Retained.keys_mem.2 m)⟩

theorem owner_bounds (i:Fin H.dates) : H.lo i≤H.word i ∧ H.word i≤H.hi i := H.subtree_bounds i (request_key _)

theorem within_subtree (i:Fin H.dates) {y:Nat} (m:y∈H.input) (l:H.lo i≤y) (r:y≤H.hi i) :
    y∈(H.row i).tree := whole_convex H.inputBST (request_branch (H.row_mem i.isLt)) (H.lo_mem i) (H.hi_mem i) m l r

theorem old_exterior {i:Fin H.dates} {y:Nat} (old:H.old i y) : y<H.lo i ∨ H.hi i<y := by
  obtain ⟨u,ui,rfl⟩:=old
  by_contra! middle
  exact (H.after ui i.isLt).1 (H.within_subtree i (request_in (H.row_mem (ui.trans i.isLt))) middle.1 middle.2)

theorem bounds_child {d:Dir} {i j:Fin H.dates} (ch:H.child d i=some j) :
    H.lo i≤H.lo j ∧ H.hi j≤H.hi i := by
  have eq:=H.child_iff.mp ch
  have sub:=side_whole d (H.row i)
  rw [←eq] at sub
  exact ⟨(H.subtree_bounds i (sub.key_mem (H.lo_mem j))).1,(H.subtree_bounds i (sub.key_mem (H.hi_mem j))).2⟩

theorem bound_at (i:Fin H.dates) {y:Nat} (m:y∈(H.row i).tree) : ∃j,H.word j=y := by
  obtain ⟨t,tm,eq⟩:=H.query_date ((request_branch (H.row_mem i.isLt)).key_mem m)
  exact ⟨⟨t,tm⟩,eq⟩

theorem true_path (i:Fin H.dates) :
    H.path i=SplayTraversal.Physical.Mixed.path H.initial H.word i :=
  congrArg (fun T=>visited T (H.word i)) (H.state_agrees i)

theorem future_barrier {i j:Fin H.dates} (ij:i<j) : Barrier (H.atDate i) (H.atDate j) := by
  rw [H.at_eq i.isLt,H.at_eq j.isLt]
  apply List.pairwise_iff_getElem.1
    (schedule_barrier H.input H.initial H.rightFirst H.inputBST H.initialBST (fun x h=>(H.same x).2 h))
  exact ij

theorem separatesLow {i j:Fin H.dates} (ij:i<j) (low:H.word j<H.lo i) :
    ∀y∈SplayTraversal.Physical.Mixed.path H.initial H.word i,H.word j<y := by
  rw [←H.true_path i]
  have outside:H.word j∉(H.row i).tree:=fun m=>low.not_ge (H.subtree_bounds i m).1
  exact (H.future_barrier ij outside).2 (low.trans_le (H.owner_bounds i).1)
theorem separatesHigh {i j:Fin H.dates} (ij:i<j) (high:H.hi i<H.word j) :
    ∀y∈SplayTraversal.Physical.Mixed.path H.initial H.word i,y<H.word j := by
  rw [←H.true_path i]
  have outside:H.word j∉(H.row i).tree:=fun m=>high.not_ge (H.subtree_bounds i m).2
  exact (H.future_barrier ij outside).1 (lt_of_le_of_lt (H.owner_bounds i).2 high)

def calendar : SplayTraversal.Physical.Mixed.Calendar H.initial H.word where
  lo:=H.lo
  hi:=H.hi
  low_request:=fun i=>H.bound_at i (H.lo_mem i)
  high_request:=fun i=>H.bound_at i (H.hi_mem i)
  bounds:=H.owner_bounds
  separatesLow:=fun _ _ ij=>H.separatesLow ij
  separatesHigh:=fun _ _ ij=>H.separatesHigh ij
  child:=H.child
  unique_child:=fun _ _ _ _ _ a b=>H.child_unique a b
  left_present:=by
    intro i j ch
    obtain ⟨ij,lo,mid⟩:=H.left_child_first ch
    have eq:=H.child_iff.mp ch
    have atj:H.word j∈side .L (H.row i):=eq ▸ request_key _
    exact ⟨ij,(H.subtree_bounds i ((side_whole _ _).key_mem atj)).1,lo,mid,H.bounds_child ch⟩
  right_present:=by
    intro i j ch
    obtain ⟨ij,hi,mid⟩:=H.right_child_first ch
    have eq:=H.child_iff.mp ch
    have atj:H.word j∈side .R (H.row i):=eq ▸ request_key _
    exact ⟨ij,hi,(H.subtree_bounds i ((side_whole _ _).key_mem atj)).2,mid,H.bounds_child ch⟩
  left_absent:=by
    intro i void j _ less
    have absent:(H.row i).left=.nil:=H.child_none.mp void
    rcases mem_node_iff.mp (H.lo_mem i) with eq|l|r
    · change _<(H.row i).key at less; omega
    · exact (not_mem_nil _ (absent ▸ l)).elim
    · have :=gt_of_IsBST_right _ _ _ (H.row_order i) r
      change _<(H.row i).key at less;omega
  right_absent:=by
    intro i void j _ greater
    have absent:(H.row i).right=.nil:=H.child_none.mp void
    rcases mem_node_iff.mp (H.hi_mem i) with eq|l|r
    · change (H.row i).key<_ at greater;omega
    · have :=lt_of_IsBST_left _ _ _ (H.row_order i) l
      change (H.row i).key<_ at greater;omega
    · exact (not_mem_nil _ (absent ▸ r)).elim

end Execution
end
end SplayLaminar.Mixed
#print axioms SplayLaminar.Mixed.Execution.calendar
