import SplayLaminar.PacketPendingBudget

namespace SplayLaminar.Packet
open Finset
noncomputable section

private theorem sum_of_distinct_rows {d n : Nat} (row : Fin d ↪o Fin n) (counts : Fin n→Nat) :
    (∑s,counts (row s)) ≤ ∑i,counts i := by
  have eq : (∑s,counts (row s)) = ∑i∈univ.image row, counts i :=
    (Finset.sum_image (fun a _ b _ h=>row.injective h)).symm
  rw [eq]
  exact sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)

/-- A calendar with arbitrary gaps between its billed dates. Later roots
need only contract across dates in this calendar. -/
theorem spaced_dates_budget {n : Nat} (days : Finset (Fin n)) (cut : Nat)
    (volume exception : Fin n→Nat) (occupied : ∀i∈days,0<volume i)
    (transition : ∀i∈days,∀j∈days,i<j → volume j < volume i ∧
      (exception i=0 → 4≤volume i → 4*volume j≤3*volume i)) :
    (cut+1)*days.card ≤ (cut+1)*(3+3*(cut.log2+1)+∑i,exception i)+∑i,volume i := by
  let d := days.card
  let row : Fin d ↪o Fin n := days.orderEmbOfFin rfl
  have valid (i : Fin d) : row i ∈ days := Finset.orderEmbOfFin_mem ..
  let pop := fun i : Fin (d+1)=>if inside : i.val<d then volume (row ⟨i.val,inside⟩) else 0
  have day (i : Fin d) : pop i.castSucc=volume (row i) := by simp [pop,i.isLt]
  have step (i : Fin d) : pop i.succ < pop i.castSucc ∧
      (exception (row i)=0 → 4 ≤ pop i.castSucc → 4*pop i.succ ≤ 3*pop i.castSucc) := by
    rw [day]
    by_cases later : i.val+1 < d
    · let j : Fin d := ⟨i.val+1,later⟩
      have order:=row.strictMono (show i<j from Nat.lt_succ_self _)
      have newpop : pop i.succ=pop j.castSucc := rfl
      rw [newpop,day]
      exact transition _ (valid i) _ (valid j) order
    · have last : pop i.succ=0 := by simp [pop,later]
      rw [last]
      exact ⟨occupied _ (valid i),by intros;omega⟩
  have total:=billed_span_budget cut pop (fun i=>exception (row i))
    (fun i=>(step i).1.le) (fun i _ _ _=>(step i).1) (fun i zero _ large=>(step i).2 zero large)
  simp_rw [day] at total
  exact total.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (sum_of_distinct_rows row exception) _))
    (sum_of_distinct_rows row volume))

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.spaced_dates_budget
