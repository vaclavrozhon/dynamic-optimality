import Splay.CohortObservedBill
import Splay.CohortRealRounds

/-! All actual tracked release rows are priced from the single global set
of nonterminal physical resident observations. -/
namespace DequeSplay.Cohort
open CohortBudget ActiveRow
noncomputable section
open Classical
variable {H : Trace}

def donorPool (H : Trace) (p : Nat) := (eligible H).filter (fun o=>o.left.donor=p)

private theorem partition_bound {X : Type*} [DecidableEq X] (E : Finset X) (D : Finset Nat)
    (classify : X→Nat) (fee : X→Nat) :
    (∑ t∈D, ∑x∈E.filter (fun x=>classify x=t),fee x) ≤ ∑x∈E,fee x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun x _=>by by_cases m : classify x∈D <;> simp [Finset.sum_ite_eq,m])

theorem one_donor_descents (H : Trace) (h : Nat→Nat) (p : Nat) :
    (release H p).descents h ≤ (∑o∈donorPool H p,price h o)+(release H p).roundFee h := by
  by_cases active : p<H.n ∧ H.op p=.pop p
  · let F:=track H p active.1 active.2
    let priceAt (t : Nat):=∑o∈(donorPool H p).filter (fun o=>o.row=t),price h o
    let raw (t : Nat):= bill (adj (F.members t)) (drop (capped h p))
    have per (t) (m : t∈F.dates) : raw t≤priceAt t+h p := by
      obtain ⟨valid,start,_,step,_⟩:=F.mem_dates.mp m
      obtain ⟨pre,post,path,_⟩:=F.date_path m
      let row:=ActiveRow.ofFollow F (by omega : p<t) valid step pre post path
      have fine:=row.row_payment h
      change raw t≤(∑o∈(eligible H).filter (fun o=>o.left.donor=p ∧ o.row=t),price h o)+h p at fine
      simpa only [priceAt,donorPool,Finset.filter_filter] using fine
    have parts : bill F.dates priceAt≤∑o∈donorPool H p,price h o := by
      have nodup : F.dates.Nodup:=(List.nodup_range (n:=H.n)).filter _
      rw [bill,←List.sum_toFinset priceAt nodup]
      exact partition_bound _ _ _ _
    have sums:=bill_mono (xs:=F.dates) per
    rw [bill_add] at sums
    have eq : bill F.dates (fun _=>h p)=F.dates.length*h p := by simp [bill]
    rw [eq] at sums
    have cons : (release H p).descents h=bill F.dates raw := by
      simp only [release,dite_eq_left active,releaseOf,Release.descents,bill,List.map_map]
      rfl
    have extra : F.dates.length*h p≤(release H p).roundFee h := by
      simp only [release,dite_eq_left active,releaseOf,Release.roundFee,List.length_map]
      change F.dates.length*h p≤(1+F.dates.length)*h p
      exact Nat.mul_le_mul_right _ (by omega)
    rw [cons]
    exact sums.trans (Nat.add_le_add parts extra)
  · simp [release,active,Release.descents,bill,Release.roundFee]

theorem genuine_descents (H : Trace) (h : Nat→Nat) :
    bill ((List.range H.n).map (release H)) (Release.descents h) ≤
      (∑o∈eligible H,price h o) + bill ((List.range H.n).map (release H)) (Release.roundFee h) := by
  simp only [bill_map]
  have part:=bill_mono (xs:=List.range H.n) (fun p _=>one_donor_descents H h p)
  rw [bill_add] at part
  apply part.trans
  apply Nat.add_le_add_right
  rw [bill,←List.sum_toFinset _ (List.nodup_range (n:=H.n))]
  exact partition_bound _ _ _ _

end
end DequeSplay.Cohort
