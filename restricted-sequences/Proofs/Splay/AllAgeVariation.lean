import Splay.AllAgeBadCoverage
import Splay.AllAgeIncidences
import Splay.AllAgeGood
import Splay.ActualLagLinear
import Splay.CohortBudgetReceipts

/-! Aggregate the real signed geometric observations. Only the true last root
of each physical round is omitted. All thresholds use cuts at the chosen
donor/center death dates, and the height measure is the actual FAR count. -/
namespace DequeSplay.Trace
open SplayAllAge
open Classical
noncomputable section
namespace ResidentObservation
variable {H : DequeSplay.Trace}

def height (H : DequeSplay.Trace) := gainHeight H.activity
def upperHeight (o : H.ResidentObservation) := min (height H o.left.donor) (height H o.left.target)
def lowerHeight (o : H.ResidentObservation) := height H o.right.target
def highNames (H : DequeSplay.Trace) (j g : ℕ) := (Finset.range H.n).filter (fun v=>j+g≤height H v)
def cuts (H : DequeSplay.Trace) (j g : ℕ) := TimeSlabs.ofCuts (highNames H j g).toList H.n

def fitSite (E : Finset H.ResidentObservation) (j g : ℕ) :=
  sitesAt E upperHeight lowerHeight j g

def accepted (E : Finset H.ResidentObservation) (b j g : ℕ) :=
  (fitSite E j g).filter (fun o=>o.Good (cuts H j g) (fun e=>e.trueLag<lagCut b g))

def rejected (E : Finset H.ResidentObservation) (b j g : ℕ) :=
  fitSite E j g \ accepted E b j g

private def code : (Σ _ : ℕ×ℕ, H.ResidentObservation) ↪ DropSite H where
  toFun q := ⟨q.2,q.1.1,q.1.2⟩
  inj' := by
    rintro ⟨⟨j,g⟩,o⟩ ⟨⟨j',g'⟩,o'⟩ eq
    cases eq; rfl

private def unroll (N : Finset ℕ) (Z : ℕ→ℕ→Finset H.ResidentObservation) :=
  ((N×ˢN).sigma (fun i=>Z i.1 i.2)).map code

private theorem unroll_mem {N Z} {s : DropSite H} :
    s∈unroll N Z ↔ s.level∈N ∧ s.slack∈N ∧ s.obs∈Z s.level s.slack := by
  cases s with
  | mk o j g =>
    constructor
    · intro present
      obtain ⟨⟨⟨i,h⟩,q⟩,found,eq⟩ := Finset.mem_map.mp present
      obtain ⟨index,entry⟩ := Finset.mem_sigma.mp found
      change DropSite.mk q i h=DropSite.mk o j g at eq
      cases eq
      exact ⟨(Finset.mem_product.mp index).1,(Finset.mem_product.mp index).2,entry⟩
    · rintro ⟨ij,ig,z⟩
      apply Finset.mem_map.mpr
      exact ⟨⟨(j,g),o⟩,Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨ij,ig⟩,z⟩,rfl⟩

private theorem unroll_card (N) (Z : ℕ→ℕ→Finset H.ResidentObservation) :
    (unroll N Z).card=∑j∈N,∑g∈N,(Z j g).card := by
  rw [unroll,Finset.card_map,Finset.card_sigma,Finset.sum_product]

theorem height_le (x : ℕ) : height H x≤H.n+1 := by
  have bound := H.activity_le x
  have hh := Nat.log2_le_self (1+H.activity x)
  change Nat.log2 (1+H.activity x)≤H.n+1
  omega

theorem light (o : H.ResidentObservation) {j : ℕ} (low : o.lowerHeight<j) :
    (H.farTimes o.right.target).length≤2^j := by
  have above := Nat.lt_log2_self (n:=1+H.activity o.right.target)
  change Nat.log2 (1+H.activity o.right.target)<j at low
  have raised := Nat.pow_le_pow_right (by decide : 0<2) (show (1+H.activity o.right.target).log2+1≤j by omega)
  change H.activity o.right.target≤_
  omega

theorem finite_budget (H : DequeSplay.Trace) :
    (Finset.range H.n).card + ∑x∈Finset.range H.n,H.activity x ≤ 2*H.n := by
  classical
  have bill := H.activity_budget
  have base := List.sum_toFinset (l:=(List.range H.n)) List.nodup_range (f:=fun x : ℕ => 1+H.activity x)
  simp only [List.toFinset_range,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.mul_one] at base
  simpa [CohortBudget.bill,←base] using bill

/-- All three failure populations in a real geometry; the late-old input
counts the actual unchanged original lag-subrun, before any height grouping. -/
theorem rejected_budget (E : Finset H.ResidentObservation) (b C : ℕ) (bp : 1≤b)
    (nonterminal : ∀o∈E,(H.atTime o.row).roots.getLast?≠some o.right.target)
    (subrun : ∀ (Z : Finset (DropSite H)) (e : H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*(∑j∈Finset.range (H.n+2),∑g∈Finset.range (H.n+2),(rejected E b j g).card)
      ≤ (4*C+2)*∑e∈H.receiptPool,e.trueLag := by
  let N := Finset.range (H.n+2)
  let Z := unroll N (rejected E b)
  have facts (s : DropSite H) (m : s∈Z) := (Finset.mem_sdiff.mp (unroll_mem.mp m).2.2)
  have ok (s : DropSite H) (m : s∈Z) := Finset.mem_filter.mp (facts s m).1
  have pay := DropSite.bad_mass Z (cuts H) (height H) H.receiptPool Receipt.trueLag b C bp
    (H.mem_receiptPool) (fun s hs=>by
      obtain ⟨_,_,up,sl⟩ := ok s hs
      exact ⟨up,sl.symm⟩)
    (fun s hs=>by
      have inside := (facts s hs).1
      have parentMem := (ok s hs).1
      rcases s.obs.cases_at (cuts H s.level s.slack) (fun e=>e.trueLag<lagCut b s.slack) with good|bad|margin
      · exact ((facts s hs).2 (Finset.mem_filter.mpr ⟨inside,good⟩)).elim
      · exact bad
      · exact (nonterminal s.obs parentMem margin.2).elim)
    (fun e _=>subrun Z e)
  simpa [Z,N,unroll_card] using pay

/-- Given the per-physical-window good estimate, combine its dyadic sum and
the entire membrane of rejected incidences. The right side is uniform in the
largest actual degree, the largest lag, and the number of levels. -/
theorem combined_budget (E : Finset H.ResidentObservation) (b C A : ℕ) (bp : 1≤b)
    (nonterminal : ∀o∈E,(H.atTime o.row).roots.getLast?≠some o.right.target)
    (slots : ∀j g,(accepted E b j g).card ≤
      A*(lagCut b g+1)^3*2^j*(highNames H j g).card)
    (subrun : ∀ (Z : Finset (DropSite H)) (e : H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((A*(b^2+1)^3)*(6*polyConst 6))*(2*H.n)+(4*C+2)*(∑e∈H.receiptPool,e.trueLag) := by
  classical
  let N := Finset.range (H.n+2)
  have cover := coordinate_cover E upperHeight lowerHeight (H.n+1)
    (fun e _=> (Nat.min_le_left ..).trans (height_le (H:=H) _)) (accepted E b) (rejected E b)
    (fun j _ g _ => by
      intro o m
      by_cases hit : o∈accepted E b j g
      · exact Finset.mem_union_left _ hit
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨m,hit⟩))
  have good := good_sum (Finset.range H.n) H.activity N N b A 3
    (fun j g=>(accepted E b j g).card) (fun j _ g _=>slots j g)
  have incoming := finite_budget H
  have cost := rejected_budget E b C bp nonterminal subrun
  have gg := good.trans (Nat.mul_le_mul_left _ incoming)
  have scaled := Nat.mul_le_mul_left b (cover.trans (Nat.add_le_add_right gg _))
  change b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤ _ at scaled
  rw [Nat.mul_add] at scaled
  calc
    _ ≤ _ := scaled
    _ ≤ b*((A*(b^2+1)^3)*(6*polyConst (2*3))*(2*H.n))+(4*C+2)*(∑e∈H.receiptPool,e.trueLag) :=
      Nat.add_le_add_left cost _
    _ = _ := by simp [Nat.mul_assoc]

theorem actual_slots (E : Finset H.ResidentObservation) (b j g : ℕ) (bp : 1≤b) :
    (accepted E b j g).card ≤ goodCoefficient*(lagCut b g+1)^3*2^j*(highNames H j g).card := by
  have pos : 0<lagCut b g := by
    unfold lagCut
    exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have flags (e : H.ResidentObservation) (m : e∈accepted E b j g) :
      e∈E ∧ e.lowerHeight<j ∧ j≤e.upperHeight ∧ e.upperHeight-j=g :=
    Finset.mem_filter.mp (Finset.mem_filter.mp m).1
  apply actual_good_bound _ _ _ _ pos (Nat.two_pow_pos j) (fun o m=>(Finset.mem_filter.mp m).2)
  · intro o m
    obtain ⟨_,low,high,eq⟩ := flags o m
    have q := Nat.min_le_left (height H o.left.donor) (height H o.left.target)
    change o.upperHeight≤height H o.left.donor at q
    have reach : j+g≤height H o.right.donor := by rw [←o.sameDonor]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr o.right.valid,reach⟩
  · intro o m
    obtain ⟨_,low,high,eq⟩ := flags o m
    have q := Nat.min_le_right (height H o.left.donor) (height H o.left.target)
    change o.upperHeight≤height H o.left.target at q
    have tag := (o.adjacent.interior (H.ordered _ o.leftLive.2.1)).1
    have alive := (H.exact_death o.leftLive.2.1 (Forest.root_mem tag)).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr alive,by omega⟩
  · intro o m; exact o.light (flags o m).2.1

/-- All area constants are fixed. Only the concrete logarithmic shrinkage
of an original lag suffix and the global first moment remain as inputs. -/
theorem physical_all_ages (E : Finset H.ResidentObservation) (b C : ℕ) (bp : 1≤b)
    (nonterminal : ∀o∈E,(H.atTime o.row).roots.getLast?≠some o.right.target)
    (subrun : ∀ (Z : Finset (DropSite H)) (e : H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((goodCoefficient*(b^2+1)^3)*(6*polyConst 6))*(2*H.n)
      +(4*C+2)*(∑e∈H.receiptPool,e.trueLag) :=
  combined_budget E b C goodCoefficient bp nonterminal (fun j g=>actual_slots E b j g bp) subrun

theorem physical_traced_bound (E : Finset H.ResidentObservation) (b C : ℕ) (bp : 1≤b)
    (nonterminal : ∀o∈E,(H.atTime o.row).roots.getLast?≠some o.right.target)
    (subrun : ∀ (Z : Finset (DropSite H)) (e : H.Receipt),
      (DropSite.oldNames Z e).card ≤ C*(1+Nat.log2 (1+e.trueLag))) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((goodCoefficient*(b^2+1)^3)*(6*polyConst 6))*(2*H.n)
      +(4*C+2)*(1600000*(H.cost+H.n)) := by
  have pool : H.receiptPool=Finset.univ := by ext e; simp
  have lag := H.all_lags_linear
  have first := physical_all_ages E b C bp nonterminal subrun
  rw [pool] at first
  exact first.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ lag) _)

end ResidentObservation
end
end DequeSplay.Trace
