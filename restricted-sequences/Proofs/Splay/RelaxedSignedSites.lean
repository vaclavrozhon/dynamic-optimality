import Splay.RelaxedNonGrowth
import Splay.RelaxedEncounterGoods
import Splay.AllAgeBills
import Splay.AllAgeIncidences
import Splay.AllAgeLag

/-! The physical site budget and the lag and age moment imply an arbitrarily
small toll for every threshold descent, for every fixed singleton allowance. -/
namespace DequeSplay.Relaxed.Trace.ResidentObservation
open SplayAllAge
noncomputable section
open Classical
variable {κ : ℕ} {H : DequeSplay.Relaxed.Trace κ}

def height (H : DequeSplay.Relaxed.Trace κ) := gainHeight H.activity
def upperHeight (o : H.ResidentObservation) := min (height H o.left.donor) (height H o.left.target)
def lowerHeight (o : H.ResidentObservation) := height H o.right.target
def highNames (H : DequeSplay.Relaxed.Trace κ) (j g : ℕ) := (Finset.range H.n).filter (fun v=>j+g≤height H v)
def fitSite (E : Finset H.ResidentObservation) (j g : ℕ) :=
  sitesAt E upperHeight lowerHeight j g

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

theorem finite_budget (H : DequeSplay.Relaxed.Trace κ) :
    (Finset.range H.n).card + ∑x∈Finset.range H.n,H.activity x ≤ 2*H.n := by
  classical
  have bill := H.activity_budget
  have base := List.sum_toFinset (l:=(List.range H.n)) List.nodup_range (f:=fun x : ℕ => 1+H.activity x)
  simp only [List.toFinset_range,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.mul_one] at base
  simpa [CohortBudget.bill,←base] using bill



def encounterGood (ageOf : H.ResidentObservation→Nat) (E : Finset H.ResidentObservation) (b j g : Nat) :=
  (fitSite E j g).filter (fun o=>o.right.trueLag<lagCut b g ∧ ageOf o<lagCut b g)

private def beyond {X : Type*} (E : Finset X) (u l w : X→Nat) (b j g : Nat) :=
  E.filter (fun o=>l o<j ∧ j≤u o ∧ u o-j=g ∧ lagCut b g≤w o)

private theorem rejected_one {X : Type*} (E : Finset X) (R : Finset Nat)
    (u l w : X→Nat) (b : Nat) (bp : 1≤b) :
    b*(∑j∈R,∑g∈R,(beyond E u l w b j g).card) ≤ ∑o∈E,(w o).sqrt := by
  classical
  let A := R×ˢR
  let select := fun (o : X) (a : Nat×Nat) => l o<a.1 ∧ a.1≤u o ∧ u o-a.1=a.2 ∧ lagCut b a.2≤w o
  let levels := fun o=>A.filter (select o)
  have shift : (∑j∈R,∑g∈R,(beyond E u l w b j g).card) = ∑o∈E,(levels o).card := by
    have prod := Finset.sum_product (s:=R) (t:=R) (fun p : Nat×Nat=>(beyond E u l w b p.1 p.2).card)
    rw [←prod]
    simp only [beyond,levels,Finset.card_filter]
    rw [Finset.sum_comm]
  rw [shift,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro o _
  apply distinct_lag_levels (levels o) Prod.snd b (w o) bp
  · rintro ⟨j,g⟩ m ⟨j',g'⟩ n eq
    change g=g' at eq
    obtain ⟨_,jhi,je,_⟩:= (Finset.mem_filter.mp m).2
    obtain ⟨_,khi,ke,_⟩:= (Finset.mem_filter.mp n).2
    dsimp at jhi je khi ke
    exact Prod.ext (by omega) eq
  · intro t m
    exact (Finset.mem_filter.mp m).2.2.2.2

theorem split_signed_variation_degree (ageOf : H.ResidentObservation→Nat) (D : Nat) (E : Finset H.ResidentObservation) (b C degree : Nat) (bp : 1≤b)
    (feesBound : (∑o∈E,o.right.trueLag.sqrt)+(∑o∈E,(ageOf o).sqrt) ≤ D)
    (slots : ∀j g,(encounterGood ageOf E b j g).card ≤
      C*(lagCut b g+1)^degree*2^j*(highNames H j g).card) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((C*(b^2+1)^degree)*(6*polyConst (2*degree)))*(2*H.n)+D := by
  let R := Finset.range (H.n+2)
  let late := beyond E upperHeight lowerHeight (fun o=>o.right.trueLag) b
  let aged := beyond E upperHeight lowerHeight ageOf b
  let good := encounterGood ageOf E b
  let other := fun j g=>late j g ∪ aged j g
  have cover := coordinate_cover E upperHeight lowerHeight (H.n+1)
    (fun o _=>(Nat.min_le_left ..).trans (height_le (H:=H) _)) good other (by
      intro j _ g _ o m
      obtain ⟨mem,low,hi,sl⟩:=Finset.mem_filter.mp m
      by_cases yl : o.right.trueLag<lagCut b g
      · by_cases young : ageOf o<lagCut b g
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,yl,young⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨mem,low,hi,sl,Nat.le_of_not_gt young⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨mem,low,hi,sl,Nat.le_of_not_gt yl⟩)))
  have pg := good_sum (Finset.range H.n) H.activity R R b C degree (fun j g=>(good j g).card)
    (fun j _ g _=>slots j g)
  have packed := pg.trans (Nat.mul_le_mul_left _ (finite_budget H))
  have one := rejected_one E R upperHeight lowerHeight (fun o=>o.right.trueLag) b bp
  have two := rejected_one E R upperHeight lowerHeight ageOf b bp
  have union : (∑j∈R,∑g∈R,(other j g).card) ≤
      (∑j∈R,∑g∈R,(late j g).card)+(∑j∈R,∑g∈R,(aged j g).card) := by
    simp only [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun g _=>Finset.card_union_le ..))
  have bad : b*(∑j∈R,∑g∈R,(other j g).card) ≤ (∑o∈E,o.right.trueLag.sqrt)+(∑o∈E,(ageOf o).sqrt) := by
    apply (Nat.mul_le_mul_left b union).trans
    rw [Nat.mul_add]
    exact Nat.add_le_add one two
  have fees:=Nat.mul_le_mul_left b cover
  rw [Nat.mul_add] at fees
  exact fees.trans (Nat.add_le_add ((Nat.mul_le_mul_left b packed).trans_eq (by ring))
    (bad.trans feesBound))

theorem signed_encounter_bound (E : Finset H.ResidentObservation)
    (D : Nat) (prod : E⊆Cohort.productiveObs H)
    (feesBound : (∑o∈E,o.right.trueLag.sqrt)+(∑o∈E,(Cohort.productiveAge o).sqrt)≤D) (b : Nat) (bp : 1≤b) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((encounterGoodCoefficient*(b^2+1)^3)*(6*polyConst 6))*(2*H.n)+D := by
  apply split_signed_variation_degree Cohort.productiveAge D E b encounterGoodCoefficient 3 bp feesBound
  intro j g
  let G:=encounterGood Cohort.productiveAge E b j g
  have flags (o : H.ResidentObservation) (m : o∈G) :
      (o.lowerHeight<j ∧ j≤o.upperHeight ∧ o.upperHeight-j=g) ∧
      o.right.trueLag<lagCut b g ∧ Cohort.productiveAge o<lagCut b g :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2,(Finset.mem_filter.mp m).2⟩
  have positive : 0<lagCut b g := by
    unfold lagCut
    exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have sub (o) (m : o∈G) : o∈E := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  apply encounter_good_bound G (highNames H j g) (lagCut b g) (2^j) positive (Nat.two_pow_pos j) (fun o m=>prod (sub o m))
    (fun o m=>(flags o m).2.1) (fun o m=>(flags o m).2.2)
  · intro o m
    obtain ⟨⟨low,ge,gap⟩,_⟩:=flags o m
    have hi : o.upperHeight≤height H o.right.donor := o.sameDonor ▸ Nat.min_le_left .. 
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr o.right.valid,by omega⟩
  · intro o m
    obtain ⟨⟨low,ge,gap⟩,_⟩:=flags o m
    have hi : o.upperHeight≤height H o.left.target := Nat.min_le_right .. 
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (owner_target_bound o.left),by omega⟩
  · exact fun o m=>o.light (flags o m).1.1

end
end DequeSplay.Relaxed.Trace.ResidentObservation
