import SplayLaminar.MixedHistory
import SplayLaminar.VisitCost

/-! The query tree supplies the physical subtree bounds. The dictionary for
the splay rotations may contain arbitrary additional ranks. -/
namespace SplayLaminar.Mixed.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical
open SplayLaminar.Preorder (Event trace trace_keys trace_zero trace_next request_in)
open Finset
noncomputable section

variable (H : Execution) (T : BinaryTree Nat)

def ambientEvents := trace T (Mixed.requests H.rightFirst H.input)

theorem ambient_length : (H.ambientEvents T).length = H.dates := by
  simpa [ambientEvents,dates,events] using congrArg List.length
    ((trace_keys T (Mixed.requests H.rightFirst H.input)).trans
      (trace_keys H.initial (Mixed.requests H.rightFirst H.input)).symm)

private theorem ambientValid {v : Nat} (h : v<H.dates) : v<(H.ambientEvents T).length := by
  rwa [H.ambient_length]

def ambientAt (i : Fin H.dates) : Event :=
  (H.ambientEvents T)[i.val]'(H.ambientValid T i.isLt)

theorem ambient_request (i : Fin H.dates) : (H.ambientAt T i).request = H.row i.val := by
  rw [row,H.at_eq i.isLt]
  have same : (H.ambientEvents T).map Event.request=H.events.map Event.request :=
    (trace_keys _ _).trans (trace_keys _ _).symm
  have h := congrArg (fun xs:List SplayLaminar.Preorder.Request=>xs[i.val]?) same
  simpa [ambientAt,List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (H.ambientValid T i.isLt : i.val<(H.ambientEvents T).length)] using h

theorem ambient_state (i : Fin H.dates) :
    (H.ambientAt T i).state = splaySeq T H.word i.castSucc := by
  have point (v : Nat) (valid:v<H.dates) :
      (H.ambientAt T ⟨v,valid⟩).state = splaySeq T H.word ⟨v,by omega⟩ := by
    induction v with
    | zero => exact trace_zero T (H.ambientValid T valid)
    | succ k ih =>
      have prev:k<H.dates:=by omega
      let j : Fin H.dates:=⟨k,prev⟩
      have a:=ih prev
      change (H.ambientAt T j).state=splaySeq T H.word j.castSucc at a
      change _=splaySeq T H.word j.succ
      rw [splaySeq_succ,←a]
      have next : (H.ambientAt T ⟨k+1,valid⟩).state =
          splay (H.ambientAt T j).state (H.ambientAt T j).request.key :=
        trace_next k (H.ambientValid T valid : k+1 < (H.ambientEvents T).length)
      exact next.trans (congrArg (splay (H.ambientAt T j).state)
        (congrArg SplayLaminar.Preorder.Request.key (H.ambient_request T j)))
  exact point i.val i.isLt

theorem ambient_hits (i : Fin H.dates) :
    (H.ambientAt T i).hits = SplayTraversal.Physical.Mixed.path T H.word i := by
  change visited (H.ambientAt T i).state (H.ambientAt T i).request.key = _
  rw [H.ambient_state,H.ambient_request];rfl

def sparseCalendar (bst : T.IsBST) (contains : ∀x∈H.input,x∈T) :
    SplayTraversal.Physical.Mixed.Calendar T H.word where
  lo:=H.lo
  hi:=H.hi
  low_request:=H.calendar.low_request
  high_request:=H.calendar.high_request
  bounds:=H.owner_bounds
  child:=H.child
  unique_child:=H.calendar.unique_child
  left_present:=H.calendar.left_present
  right_present:=H.calendar.right_present
  left_absent:=H.calendar.left_absent
  right_absent:=H.calendar.right_absent
  separatesLow:=by
    intro i j ij low
    have all:=schedule_barrier H.input T H.rightFirst H.inputBST bst contains
    have b:Barrier (H.ambientAt T i) (H.ambientAt T j):=
      List.pairwise_iff_getElem.1 all i.val j.val _ _ ij
    rw [Barrier,H.ambient_request T i,H.ambient_request T j,H.ambient_hits T i] at b
    exact (b (fun h=>low.not_ge (H.subtree_bounds i h).1)).2 (low.trans_le (H.owner_bounds i).1)
  separatesHigh:=by
    intro i j ij high
    have all:=schedule_barrier H.input T H.rightFirst H.inputBST bst contains
    have b:Barrier (H.ambientAt T i) (H.ambientAt T j):=
      List.pairwise_iff_getElem.1 all i.val j.val _ _ ij
    rw [Barrier,H.ambient_request T i,H.ambient_request T j,H.ambient_hits T i] at b
    exact (b (fun h=>high.not_ge (H.subtree_bounds i h).2)).1 ((H.owner_bounds i).2.trans_lt high)

theorem sparse_exterior_budget (bst : T.IsBST) (contains : ∀x∈H.input,x∈T) :
    (∑i : Fin H.dates, ((SplayTraversal.Physical.Mixed.path T H.word i).toFinset.filter
      (fun y => y<H.lo i ∨ H.hi i<y)).card) ≤
      15*H.dates+4*(SplayTraversal.Physical.Mixed.names T H.word).card := by
  let C:=H.sparseCalendar T bst contains
  have has (i:Fin H.dates) : H.word i∈T := contains _ (request_in (H.row_mem i.isLt))
  exact SplayTraversal.Physical.Mixed.exterior_budget C bst has
    (fun i j d child=>SplayTraversal.Physical.Mixed.nonempty_child T H.word bst has C child)

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.sparse_exterior_budget
