import Splay.RelaxedCutWeight
import Splay.RelaxedColumns
import Splay.RelaxedLag
import Splay.CohortBudgetReceipts

/-! The horizontal encounter calendar pays all non-growing acquisitions for
every fixed singleton allowance. -/
namespace DequeSplay.Relaxed.Trace
variable {κ : Nat}

noncomputable def shortMarks (H : Trace κ) (k : Nat) : Finset H.Receipt := by
  classical
  exact H.nonGrowReceipts.filter (fun e => e.trueLag<k)

def lagCoeff (κ : Nat) := 200000*(κ+4)*(κ+3)

theorem many_lagged (H : Trace κ) (R : Finset H.Receipt) (k : Nat) :
    k*(R.filter (fun e=>k≤e.trueLag)).card ≤ lagCoeff κ*(H.cost+H.n) := by
  classical
  let bad := R.filter (fun e=>k≤e.trueLag)
  have l : k*bad.card ≤ ∑ e∈bad,e.trueLag := by
    calc
      _ = ∑ _e∈bad,k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun e he=>(Finset.mem_filter.mp he).2)
  have v := H.actual_lag_linear bad
  have base : 2*H.cost+(κ+1)*H.n ≤ (κ+3)*(H.cost+H.n) := by
    nlinarith only [Nat.zero_le (κ*H.cost),Nat.zero_le H.cost,Nat.zero_le H.n]
  exact l.trans (v.trans (by simpa [lagCoeff,Nat.mul_assoc] using Nat.mul_le_mul_left (200000*(κ+4)) base))

end DequeSplay.Relaxed.Trace

namespace DequeSplay.Relaxed.Trace.Encounter
open DequeHorizontal CohortBudget Finset
noncomputable section
open Classical
variable {κ : Nat} {H : Trace κ}

theorem receipt_weight (E : Finset H.Receipt) (A D : Finset Nat) (k K : Nat)
    (short : ∀e∈E,e.trueLag<k) (low : ∀e∈E,H.activity e.target≤K)
    (target : ∀e∈E,e.target∈D) (donor : ∀e∈E,e.donor∈A) :
    E.card ≤ (∑z∈D,H.activity z)+
      k*((k+1)*((5*chunkCoefficient)*((K+2)*(A.card+1))+A.card)) := by
  let J := TimeSlabs.ofCuts A.toList H.n
  have use := sites_budget E ofReceipt J A (A.card+1) k K
    (fun e me=>(at_receipt_lag e J).trans_lt (short e me)) low donor
    (fun e _=>by
      have early := e.tagOnCapture.1
      have before := e.before
      have valid := e.valid
      change J.index e.date < A.card+1
      simpa [J] using Nat.lt_succ_of_le (TimeSlabs.within A.toList H.n (t:=e.date) (by omega)))
  rw [Nat.max_eq_right (Nat.le_succ _)] at use
  change (ReceiptSites.sites E J).card≤_ at use
  have weight := ReceiptCutWeight.target_weight E A D k target donor short
  rw [Nat.mul_comm k]
  exact weight.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ use) _)

def shortLayer (H : Trace κ) (k j : Nat) :=
  (H.shortMarks k).filter (fun e=>rank H.activity e.target=j)

theorem layer_bound (H : Trace κ) (k j : Nat) :
    (shortLayer H k j).card ≤ bill (targets H.activity H.n j) H.activity+
      DequeSplay.Trace.ReceiptRows.rectCoeff k*2^j*(donors H.activity H.n j).length := by
  let E := shortLayer H k j
  let ds := donors H.activity H.n j
  let ts := targets H.activity H.n j
  have dsort : ds.Nodup := (List.nodup_range).filter _
  have tsort : ts.Nodup := (List.nodup_range).filter _
  have dcard : ds.toFinset.card=ds.length := List.toFinset_card_of_nodup dsort
  have tfee : (∑x∈ts.toFinset,H.activity x)=bill ts H.activity := List.sum_toFinset _ tsort
  have low (e : H.Receipt) (me : e∈E) : H.activity e.target≤2^(j+1) := by
    have level := (Finset.mem_filter.mp me).2
    have above := Nat.lt_log2_self (n:=1+H.activity e.target)
    change (1+H.activity e.target).log2=j at level
    rw [level] at above; omega
  have tg (e : H.Receipt) (me : e∈E) : e.target∈ts.toFinset := by
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (owner_target_bound e),by simpa using (Finset.mem_filter.mp me).2⟩)
  have dn (e : H.Receipt) (me : e∈E) : e.donor∈ds.toFinset := by
    obtain ⟨mark,level⟩ := Finset.mem_filter.mp me
    obtain ⟨growing,_⟩ := Finset.mem_filter.mp (show e∈H.shortMarks k from mark)
    have small := (Finset.mem_filter.mp (show e∈H.nonGrowReceipts from growing)).2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr e.valid,
      by simpa only [decide_eq_true_eq,←level] using small⟩)
  by_cases dnil : ds=[]
  · have zero : E=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e m=>by simpa [dnil] using dn e m)
    change E.card≤_
    rw [zero]; simp
  · have each := receipt_weight E ds.toFinset ts.toFinset k (2^(j+1))
      (fun e me=>(Finset.mem_filter.mp (show e∈H.shortMarks k from (Finset.mem_filter.mp me).1)).2)
      low tg dn
    rw [tfee,dcard] at each
    have pos := Nat.two_pow_pos j
    have dnpos := List.length_pos_iff.mpr dnil
    have area : (2^(j+1)+2)*(ds.length+1) ≤ 8*2^j*ds.length := by
      have r : 2^(j+1)+2≤4*2^j := by rw [pow_succ]; omega
      have c : ds.length+1≤2*ds.length := by omega
      exact (Nat.mul_le_mul r c).trans_eq (by ring)
    have row : ds.length≤2^j*ds.length := by
      simpa using Nat.mul_le_mul_right ds.length (show 1≤2^j by omega)
    have rfee : (5*chunkCoefficient)*((2^(j+1)+2)*(ds.length+1))+ds.length ≤
        (40*chunkCoefficient+1)*(2^j*ds.length) := by
      have haveArea := Nat.mul_le_mul_left (5*chunkCoefficient) area
      nlinarith only [haveArea,row]
    have f := Nat.mul_le_mul_left k (Nat.mul_le_mul_left (k+1) rfee)
    have kk : k*((k+1)*((40*chunkCoefficient+1)*(2^j*ds.length))) ≤
        DequeSplay.Trace.ReceiptRows.rectCoeff k*2^j*ds.length := by
      unfold DequeSplay.Trace.ReceiptRows.rectCoeff
      have g := Nat.mul_le_mul_right ((k+1)*((40*chunkCoefficient+1)*(2^j*ds.length))) (Nat.le_succ k)
      nlinarith only [g]
    exact each.trans (Nat.add_le_add_left (f.trans kk) _)

theorem short_count (H : Trace κ) (k : Nat) :
    (H.shortMarks k).card ≤ (1+2*DequeSplay.Trace.ReceiptRows.rectCoeff k)*(2*H.n) := by
  let N := H.n+1
  have bounded : ∀ e∈H.shortMarks k, rank H.activity e.target∈Finset.range N := by
    intro e _
    have larg := H.activity_le e.target
    have lg : (1+H.activity e.target).log2 < 1+H.activity e.target :=
      (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
    apply Finset.mem_range.mpr
    unfold rank
    dsimp [N]; omega
  have total : (H.shortMarks k).card=bill (List.range N) (fun j=>(shortLayer H k j).card) := by
    have sum := Finset.card_eq_sum_card_fiberwise bounded
    have same := List.sum_toFinset (fun j=>(shortLayer H k j).card) (List.nodup_range (n:=N))
    rw [List.toFinset_range] at same
    exact sum.trans same
  rw [total]
  have groupedBound := bill_mono (xs:=List.range N) (fun j _=>layer_bound H k j)
  have pull : (fun j=>DequeSplay.Trace.ReceiptRows.rectCoeff k*2^j*(donors H.activity H.n j).length) =
      fun j=>DequeSplay.Trace.ReceiptRows.rectCoeff k*(2^j*(donors H.activity H.n j).length) := by funext j; ring
  rw [bill_add,pull,bill_mul] at groupedBound
  have target := target_bank H.activity H.n N
  have donor := Nat.mul_le_mul_left (DequeSplay.Trace.ReceiptRows.rectCoeff k) (donor_bank H.activity H.n N)
  have budget := H.activity_budget
  have individual : bill (List.range H.n) H.activity ≤ bill (List.range H.n) (fun x=>1+H.activity x) :=
    bill_mono (fun _ _=>by omega)
  nlinarith only [groupedBound,target,donor,budget,individual,Nat.mul_le_mul_left (2*DequeSplay.Trace.ReceiptRows.rectCoeff k) budget]

theorem raw_small :
    Small (fun H : Trace κ => bill H.rawPairs (nongrowth (rank H.activity))) Trace.cost Trace.n := by
  intro b
  let k := (lagCoeff κ)*(b+1)
  refine ⟨b*(1+2*(1+2*DequeSplay.Trace.ReceiptRows.rectCoeff k))+1,fun H=>?_⟩
  let big := H.nonGrowReceipts.filter (fun e=>¬e.trueLag<k)
  let small := H.shortMarks k
  have split : small.card+big.card=H.nonGrowReceipts.card := Finset.card_filter_add_card_filter_not _
  have l := H.many_lagged H.nonGrowReceipts k
  have same : H.nonGrowReceipts.filter (fun e=>k≤e.trueLag)=big := by
    ext e; simp [big]
  rw [same] at l
  have long : b*big.card≤H.cost+H.n := by
    have pos : 0 < lagCoeff κ := by unfold lagCoeff; positivity
    have paid : (lagCoeff κ)*(b*big.card) ≤ (lagCoeff κ)*(H.cost+H.n) := by
      dsimp [k] at l
      nlinarith only [l,Nat.zero_le big.card]
    exact Nat.le_of_mul_le_mul_left paid pos
  have sh := short_count H k
  change small.card≤_ at sh
  have pool := H.raw_nongrowth_le
  have base := Nat.mul_le_mul_left b (show bill H.rawPairs (nongrowth (rank H.activity))≤H.n+small.card+big.card by omega)
  nlinarith only [base,long,Nat.mul_le_mul_left b sh]

end
end DequeSplay.Relaxed.Trace.Encounter

namespace DequeSplay.Relaxed.Trace
open CohortBudget

theorem encounter_raw_small {κ : Nat} :
    Small (fun H : Trace κ => bill H.rawPairs (nongrowth (rank H.activity))) Trace.cost Trace.n :=
  Encounter.raw_small

end DequeSplay.Relaxed.Trace
