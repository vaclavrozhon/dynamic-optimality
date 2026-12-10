import Splay.SummableExceptionCount
import SplayLaminar.SummableGrowth
import SplayLaminar.SummableTerminal

/-! Width-free amortisation for the actual owner steps outside a release
and for the endpoints of its paid rounds. Both ledgers use the same
resident-volume bound, with a donor-specific threshold. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Relaxed DequeSplay.CohortBudget
open DequeSplay.Relaxed.Trace.Summable Finset
noncomputable section
open Classical

theorem height_square (h : Nat) : (1+h)^2≤8*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    by_cases tiny : h<2
    · interval_cases h <;> decide
    · have step : (1+(h+1))^2≤2*(1+h)^2 := by nlinarith only [Nat.mul_self_le_mul_self (show 2≤h by omega)]
      rw [pow_succ 2 h];nlinarith only [step,ih]

theorem owner_sum (n : Nat) (es : List OwnerStep) (w : Nat→Nat) (valid : ∀e∈es,e.old<n) :
    (∑p∈range n,w p*((es.filter (fun e=>e.old==p)).length))=bill es (fun e=>w e.old) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have part (p : Nat) : w p*((e::es).filter (fun z=>z.old==p)).length =
        (if p=e.old then w p else 0)+w p*(es.filter (fun z=>z.old==p)).length := by
      by_cases eq : e.old=p
      · subst p;simp [Nat.mul_add,Nat.mul_succ,Nat.add_comm]
      · simp [eq,Ne.symm eq]
    simp_rw [part]
    rw [sum_add_distrib,ih (fun _ h=>valid _ (by simp [h]))]
    simp [mem_range.mpr (valid e (by simp))]

theorem weighted_fees (b : Nat) :
    ∃C : Nat,∀q,∀H : Relaxed.Trace q,
      b*(bill (Cohort.paidExternal H) (fun e=>1+rank H.activity e.old) +
        bill (List.range H.n) (fun p=>(1+rank H.activity p)*(1+(Cohort.paidRelease H p).rounds.length)))
      ≤ H.cost+C*(H.n+actualMeter H) := by
  let c:=32*b*(b+1)+4*b
  refine ⟨16*c+1,?_⟩
  intro q H
  let w (p : Nat) := 1+rank H.activity p
  let extra (p : Nat) := Cohort.externalCount H p
  let rounds (p : Nat) := (Cohort.paidRelease H p).rounds.length
  have per (p : Nat) : 2*b*(w p*extra p+w p*(1+rounds p))≤
      residentVolume H p+(8*c)*(1+H.activity p) := by
    let L := 8*(b+1)*w p
    let g := (largeDates H p L).card
    have count : extra p+1+rounds p≤2*L+2+4*g := by
      have a:=Cohort.external_count H p L
      have z:=Cohort.release_date_price H p L
      dsimp only [extra,rounds,g];omega
    have row : L*g≤residentVolume H p := large_price H p L
    have pay : 8*b*w p*g≤residentVolume H p := by dsimp [L] at row;nlinarith only [row,Nat.zero_le (w p*g)]
    have scale := Nat.mul_le_mul_left (2*b*w p) count
    have wpos : 1≤w p := by dsimp [w];omega
    have w2 : w p≤(w p)^2 := by nlinarith only [Nat.mul_le_mul_left (w p) wpos]
    have square : (w p)^2≤8*(1+H.activity p) := (height_square _).trans (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega : 1+H.activity p≠0)))
    have low := Nat.mul_le_mul_left (4*b) w2
    have budget:=Nat.mul_le_mul_left c square
    dsimp only [L] at scale
    dsimp only [c] at budget ⊢
    nlinarith only [scale,pay,low,budget]
  have grand:=sum_le_sum (s:=range H.n) (fun p _=>per p)
  simp only [sum_add_distrib,←Finset.mul_sum] at grand
  have activity:=H.activity_budget
  unfold bill at activity
  rw [range_invoice] at activity
  have a := Nat.mul_le_mul_left (8*c) activity
  rw [Finset.sum_add_distrib] at a
  have v := (resident_volume H).trans (paid_volume H)
  have eq := owner_sum H.n (Cohort.paidExternal H) w (fun e m=>
    (Cohort.owner_real_bound ((H.owner_step_iff e).mp (List.mem_filter.mp m).1)).1)
  change (∑p∈range H.n,w p*extra p)=_ at eq
  rw [eq] at grand
  change b*(bill (Cohort.paidExternal H) (fun e=>w e.old) +
      ((List.range H.n).map (fun p=>w p*(1+rounds p))).sum)≤_
  rw [range_invoice]
  nlinarith only [grand,a,v,Nat.zero_le (c*actualMeter H),Nat.zero_le (H.n+actualMeter H)]

theorem fee_budgets (b : Nat) :
    ∃C : Nat,∀q,∀H : Relaxed.Trace q,
      b*externalFee H (rank H.activity)≤H.cost+C*(H.n+actualMeter H) ∧
      b*bill (armReleases H) (Release.roundFee (rank H.activity))≤H.cost+C*(H.n+actualMeter H) := by
  obtain ⟨C,small⟩:=weighted_fees b
  refine ⟨C,?_⟩
  intro q H
  have total:=small q H
  have outside : externalFee H (rank H.activity)≤bill (Cohort.paidExternal H) (fun e=>1+rank H.activity e.old) := by
    rw [externalFee,bill_map];apply bill_mono;intros;omega
  have endpoints : bill (armReleases H) (Release.roundFee (rank H.activity))≤
      bill (List.range H.n) (fun p=>(1+rank H.activity p)*(1+(Cohort.paidRelease H p).rounds.length)) := by
    rw [armReleases,bill_map];apply bill_mono;intro p _
    simp only [Release.roundFee,Cohort.paid_release_donor]
    nlinarith
  constructor
  · exact (Nat.mul_le_mul_left b (outside.trans (Nat.le_add_right _ _))).trans total
  · exact (Nat.mul_le_mul_left b (endpoints.trans (Nat.le_add_left _ _))).trans total

theorem external_units (b : Nat) :
    ∃C : Nat,∀q,∀H : Relaxed.Trace q,
       b*(Cohort.paidExternal H).length≤H.cost+C*(H.n+actualMeter H) := by
  obtain ⟨C,total⟩:=weighted_fees b
  refine ⟨C,?_⟩
  intro q H
  have per : bill (Cohort.paidExternal H) (fun _=>1)≤
      bill (Cohort.paidExternal H) (fun e=>1+rank H.activity e.old) := bill_mono (fun _ _=>by omega)
  have len (xs : List OwnerStep) : bill xs (fun _=>1)=xs.length := by
    induction xs with
    | nil => rfl
    | cons a as ih => simp only [bill_cons,List.length_cons,ih];omega
  rw [len] at per
  exact (Nat.mul_le_mul_left b (per.trans (Nat.le_add_right _ _))).trans (total q H)

#print axioms external_units
#print axioms weighted_fees
#print axioms fee_budgets
end
end SplayLaminar.ArmWord
