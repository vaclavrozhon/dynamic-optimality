module
public import SplayLaminar.PhysicalSites
public import SplayTraversal.Lifetime
import Mathlib.Tactic

/-! The total count of physical identifiers in the original full visit
rows is priced by the native AlgoLib rotation (frame) cost plus the number
of successful searches. No geometric cost abstraction occurs here. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset Classical
noncomputable section

theorem trace_zero (T : BinaryTree Nat) {w : List Request} (h : 0<(trace T w).length) :
    (trace T w)[0].state=T := by
  cases w with
  | nil => exact False.elim (by change 0<0 at h;omega)
  | cons => rfl

theorem trace_next {T : BinaryTree Nat} {w : List Request} (k : Nat) (h : k+1<(trace T w).length) :
    (trace T w)[k+1].state=splay ((trace T w)[k].state) ((trace T w)[k].request.key) := by
  induction k generalizing w T with
  | zero =>
    cases w with
    | nil => simp [trace] at h
    | cons q qs =>
      cases qs with
      | nil => exact False.elim (by change 1<1 at h;omega)
      | cons => rfl
  | succ k ih =>
    cases w with
    | nil => simp [trace] at h
    | cons q qs =>
      simp only [trace,List.length_cons,Nat.add_lt_add_iff_right] at h
      simpa only [trace,List.getElem_cons_succ] using ih (T:=splay T q.key) (w:=qs) h

namespace Execution
variable (H : Execution)
def word (i : Fin H.dates) := (H.row i.val).key

theorem state_agrees : ∀i : Fin H.dates,(H.atDate i.val).state = splaySeq H.initial H.word i.castSucc := by
  intro i
  have exactAt (k : Nat) (h : k<H.dates) :
      (H.atDate k).state = splaySeq H.initial H.word ⟨k,by omega⟩ := by
    induction k with
    | zero =>
      rw [H.at_eq h]
      exact trace_zero H.initial h
    | succ k ih =>
      have prev : k<H.dates := by omega
      let index : Fin H.dates := ⟨k,prev⟩
      change _=splaySeq H.initial H.word index.succ
      rw [splaySeq_succ]
      have curr := ih prev
      change (H.atDate k).state=splaySeq H.initial H.word index.castSucc at curr
      rw [←curr]
      change _=splay (H.atDate k).state (H.atDate k).request.key
      rw [H.at_eq h,H.at_eq prev]
      exact trace_next _ h
  exact exactAt i.val i.isLt

theorem actual_cost :
    (H.rowCost (range H.dates) : ℝ) = splay.sequence_cost H.initial H.word + H.dates := by
  have inside (i : Fin H.dates) : H.word i∈H.initial :=
    (H.same _).2 (request_in (H.row_mem i.isLt))
  rw [seq_cost H.word H.initialBST inside]
  change ((∑t∈range H.dates,(H.atDate t).hits.length : Nat):ℝ)=_
  rw [Nat.cast_sum,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change ((visited (H.atDate i.val).state (H.word i)).length : ℝ)=_
  rw [H.state_agrees i]

#print axioms actual_cost
end Execution
end
end SplayLaminar.Preorder
