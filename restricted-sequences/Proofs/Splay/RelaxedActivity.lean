import Splay.CohortBudgetDyadic
import Splay.CohortBudgetLinear
import Splay.RelaxedReceipts

/-! Actual target-sensitive receipt rectangles, restricted by physical
promotion count. The dyadic bins are summed without a largest-height factor. -/
namespace DequeSplay.Relaxed
open DequeSplay.CohortBudget
namespace Trace
variable {κ : Nat}

noncomputable def activity (H : Trace κ) (x : Nat) := (H.farTimes x).length

theorem activity_le (H : Trace κ) (x : Nat) : H.activity x ≤ H.n := by
  classical
  simpa [activity,farTimes] using
    (List.length_filter_le (fun t => decide ((H.op t).Far x)) (List.range H.n))

theorem activity_budget (H : Trace κ) : bill (List.range H.n) (fun x => 1+H.activity x) ≤ 2*H.n := by
  classical
  have far (x : Nat) : H.activity x =
      bill (List.range H.n) (fun t => if (H.op t).Far x then 1 else 0) := by
    simp [activity,farTimes,filter_len]
  have byDate (t : Nat) : bill (List.range H.n) (fun x => if (H.op t).Far x then 1 else 0) ≤ 1 := by
    cases h : H.op t with
    | push x => simp [Op.Far,bill]
    | pop x => simp [Op.Far,bill]
    | shift y =>
      simp only [Op.Far,Op.shift.injEq,reduceCtorEq,or_false]
      rw [one_bin]; split <;> omega
    | pushMax y =>
      simp only [Op.Far,Op.pushMax.injEq,reduceCtorEq,false_or]
      rw [one_bin]; split <;> omega
  rw [bill_add]
  rw [show H.activity = fun x => bill (List.range H.n) (fun t => if (H.op t).Far x then 1 else 0) from funext far]
  rw [bill_swap]
  have total := bill_mono (xs:=List.range H.n) (fun t _ => byDate t)
  have fees : bill (List.range H.n) (fun _ => 1) = H.n := by simp [bill]
  rw [fees] at total ⊢
  omega

end Trace
end DequeSplay.Relaxed
