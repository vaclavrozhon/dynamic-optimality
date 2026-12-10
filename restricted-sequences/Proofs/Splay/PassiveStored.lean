import Splay.RelaxedPreviousRounds
import Splay.PassiveAge
namespace DequeSplay.Relaxed.Cohort
noncomputable section
open Classical
variable {κ : Nat}
theorem stored_receipts_le_paid {H : Trace κ} (o : H.ResidentObservation)
    (U : Finset H.Receipt) (cut : Nat) (held : o.left.acquire≤cut) :
    ((U.filter (fun e=>e.donor=o.left.target ∧ cut<e.acquire ∧ e.acquire<o.row)).card) ≤
      (((track H o.left.donor o.left.valid (receipt_donor_pop o.left)).paidDates.toFinset).filter
        (·<o.row)).card := by
  apply Finset.card_le_card_of_injOn (f:=Trace.Receipt.acquire)
  · intro e m
    obtain ⟨_,don,lo,hi⟩:=Finset.mem_filter.mp m
    have cap := e.pair
    rw [don] at cap
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((track H o.left.donor o.left.valid (receipt_donor_pop o.left)).paid_mem.mpr
        ⟨earlier_win_is_round o cap (held.trans_lt lo) hi,fun empty=>by simp [Trace.Capture,empty] at cap⟩),hi⟩
  · intro a ma b mb eq
    have owner:=(Finset.mem_filter.mp ma).2.1.trans (Finset.mem_filter.mp mb).2.1.symm
    exact a.equal_of_acquire b owner eq

end
end DequeSplay.Relaxed.Cohort
