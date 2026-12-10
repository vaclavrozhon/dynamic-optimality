import SplayLaminar.AtomInterval
import SplayLaminar.AtomTariff
import Mathlib.Tactic

/-! The initial two-sided phase of a true retained atom, end to end.
The only inputs are the two physical BSTs, the retained original
subtree, an atom color, and an end date preceding its first true own
pivot. All row and mate charges are the original physical budgets. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

theorem all_present (i : Fin H.dates) : H.word i∈H.initial :=
  (H.same _).2 (request_in (H.row_mem i.isLt))

theorem enumerates : ∀x∈H.initial,∃i : Fin H.dates,H.word i=x := by
  intro x xm
  obtain ⟨t,tm,eq⟩ := H.query_date ((H.same x).1 xm)
  exact ⟨⟨t,tm⟩,eq⟩

theorem first_phase {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    (c : Nat) (a b : Fin (H.dates+1)) (ab : a≤b) (first : ∀u∈H.atomOwners R c,b.val≤u) :
    (∑i∈during a b,((H.freshNames i.val).filter (fun x=>color (H.forkNames R) x=c)).card) ≤
      5*H.atomSize (H.forkNames R) c+7*H.atomDates (H.forkNames R) (H.rowsOf R) c+
        H.atomPartners (H.forkNames R) (H.rowsOf R) c := by
  let D := H.forkNames R
  by_cases pos : 0<H.atomSize D c
  · obtain ⟨lo,hi,span⟩ := H.atom_range pos
    have before (i : Fin H.dates) (iIn : i∈during a b) : ∀u∈H.atomOwners R c,i.val≤u :=
      fun u um=>(during_mem.1 iIn).2.le.trans (first u um)
    have raw := singleton_span H.word H.initialBST H.all_present H.enumerates H.avoids231 H.word_injective
      span.1 a b ab (fun i ib=>H.virgin_before closed kept span i (fun u um=>ib.trans_le (first u um)))
    have ground (i : Fin H.dates) (iIn : i∈during a b) (y : Nat) (hit : y∈rowHits H.initial H.word i lo hi) :
        i.val∈H.rowsOf R ∧ H.Alive R c i.val y :=
      H.first_live_support closed kept span i (before i iIn) hit
    have fee := H.interval_receipt_sum (during a b) D (H.rowsOf R) c (fun _=>lo) (fun _=>hi)
      (fun i im y ym=>⟨(ground i im y ym).1,(ground i im y ym).2.1⟩)
    have active := H.interval_positive_sum (during a b) R c (fun _=>lo) (fun _=>hi) ground
    have vol := sum_congr (s₁:=during a b) rfl (fun i im=>H.initial_volume closed kept span i (before i im))
    rw [vol,H.interval_mass span] at raw
    exact raw.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 7 active) _) fee)
  · have no : H.allNames.filter (fun x=>color D x=c)=∅ := card_eq_zero.1 (Nat.eq_zero_of_not_pos pos)
    have zero (i : Fin H.dates) : (H.freshNames i.val).filter (fun x=>color D x=c)=∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro x mem
      obtain ⟨fresh,col⟩ := mem_filter.1 mem
      have present := H.on_input i.isLt ((H.mem_fresh i.isLt).1 fresh).1
      have orig : x∈H.allNames.filter (fun z=>color D z=c) := mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 present),col⟩
      rw [no] at orig
      exact notMem_empty _ orig
    simp only [←show D=H.forkNames R from rfl,zero,card_empty,sum_const_zero,Nat.zero_le]

#print axioms first_phase
end
end SplayLaminar.Preorder.Execution
