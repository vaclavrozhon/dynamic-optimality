import Splay.PassiveAgeBudget
import Splay.PassiveEncounterGoods
import Splay.RelaxedSignedSites
import Splay.RelaxedReceiptAge
namespace DequeSplay.Relaxed.Trace.ResidentObservation
open Classical SplayAllAge
noncomputable section
variable {κ q : Nat} {H : Trace κ}
theorem paid_mixed_age (w : H.PaidWidth q) (E : Finset H.ResidentObservation) (age : H.ResidentObservation→ℕ)
    (separate : ∀o∈E,∀p∈E,o.right=p.right → age o=age p → o=p) :
    2*(∑o∈E,o.right.trueLag.sqrt) ≤ 2*(∑o∈E,(1+age o))+
      200000*(q+4)*(2*H.cost+(q+1)*H.n) := by
  have group := Finset.sum_fiberwise_of_maps_to
      (t:=Finset.univ) (g:=fun o : H.ResidentObservation=>o.right)
      (fun o (_ : o∈E)=>Finset.mem_univ _) (fun o=>o.right.trueLag.sqrt)
  have localSum (e : H.Receipt) :
      (∑o∈E.filter (fun x=>x.right=e),o.right.trueLag.sqrt)=rightMultiplicity E e*e.trueLag.sqrt := by
    calc
      _ = ∑_o∈E.filter (fun x=>x.right=e),e.trueLag.sqrt :=
        Finset.sum_congr rfl (fun o ho=>by rw [(Finset.mem_filter.mp ho).2])
      _ = _ := by simp [rightMultiplicity]
  simp_rw [localSum] at group
  rw [←group]
  exact (SplayRoundAge.mixed_lag Finset.univ (rightMultiplicity E) Receipt.trueLag).trans
    (Nat.add_le_add (right_square_of_age E age separate) (PaidWidth.all_lags_linear H w))

theorem paid_combined (w : H.PaidWidth q) (E : Finset H.ResidentObservation) (age : H.ResidentObservation→ℕ)
    (B : ℕ) (fund : (∑o∈E,(1+age o)) ≤ B*(H.cost+H.n))
    (separate : ∀o∈E,∀p∈E,o.right=p.right → age o=age p → o=p) :
    (∑o∈E,o.right.trueLag.sqrt)+(∑o∈E,(age o).sqrt) ≤
      (3*B+200000*(q+4)*(q+3))*(H.cost+H.n) := by
  have ages : (∑o∈E,(age o).sqrt) ≤ ∑o∈E,(1+age o) :=
    Finset.sum_le_sum (fun o _=>by have small:=Nat.sqrt_le_self (age o);omega)
  have lag := (paid_mixed_age w E age separate).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 fund) _)
  have compare : 2*H.cost+(q+1)*H.n ≤ (q+3)*(H.cost+H.n) := by
    nlinarith only [Nat.zero_le (q*H.cost),Nat.zero_le H.cost,Nat.zero_le H.n]
  have loose := Nat.mul_le_mul_left (200000*(q+4)) compare
  calc
    _ ≤ (2*(B*(H.cost+H.n))+200000*(q+4)*((q+3)*(H.cost+H.n)))+B*(H.cost+H.n) := by omega
    _ = _ := by ring
theorem paid_signed_bound (E : Finset H.ResidentObservation)
    (D : Nat) (prod : E⊆Cohort.paidObs H)
    (feesBound : (∑o∈E,o.right.trueLag.sqrt)+(∑o∈E,(Cohort.paidAge o).sqrt)≤D) (b : Nat) (bp : 1≤b) :
    b*(∑o∈E,(o.upperHeight-o.lowerHeight)) ≤
      b*((encounterGoodCoefficient*(b^2+1)^3)*(6*polyConst 6))*(2*H.n)+D := by
  apply split_signed_variation_degree Cohort.paidAge D E b encounterGoodCoefficient 3 bp feesBound
  intro j g
  let G:=encounterGood Cohort.paidAge E b j g
  have flags (o : H.ResidentObservation) (m : o∈G) :
      (o.lowerHeight<j ∧ j≤o.upperHeight ∧ o.upperHeight-j=g) ∧
      o.right.trueLag<lagCut b g ∧ Cohort.paidAge o<lagCut b g :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2,(Finset.mem_filter.mp m).2⟩
  have positive : 0<lagCut b g := by
    unfold lagCut
    exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have sub (o) (m : o∈G) : o∈E := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  apply paid_good_bound G (highNames H j g) (lagCut b g) (2^j) positive (Nat.two_pow_pos j) (fun o m=>prod (sub o m))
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
