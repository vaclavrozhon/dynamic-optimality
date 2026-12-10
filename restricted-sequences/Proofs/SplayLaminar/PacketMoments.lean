import SplayLaminar.PacketRefinement
import SplayLaminar.PacketInjection

/-! Simultaneous first-exposure cohorts.  An arbitrary number of foreign
roots may occur between cohort roots. Only the two outer names can match
outside their common interval color. -/
namespace SplayLaminar.Packet
open Finset Classical
noncomputable section

def Neighbors (R : Finset Nat) (a b : Nat) : Prop :=
  a∈R ∧ b∈R ∧ a≠b ∧ ∀z∈R, ¬(min a b < z ∧ z < max a b)

theorem crossing_at_an_end (R E : Finset Nat) (f : Nat→Nat) (mono : Monotone f)
    (roots : E⊆R) (uniform : ∀a∈E,∀b∈E,f a=f b) :
    (E.filter (fun y=> ∃z,Neighbors R y z ∧ f y≠f z)).card ≤ 2 := by
  classical
  by_cases empty:E=∅
  · simp [empty]
  have ne:=Finset.nonempty_iff_ne_empty.mpr empty
  let lo:=E.min' ne
  let hi:=E.max' ne
  have low:lo∈E:=min'_mem _ _
  have high:hi∈E:=max'_mem _ _
  have subset:E.filter (fun y=>∃z,Neighbors R y z ∧ f y≠f z)⊆{lo,hi} := by
    intro y ym
    obtain ⟨ey,z,⟨_,_,dif,gap⟩,color⟩:=mem_filter.mp ym
    have yl:lo≤y:=min'_le _ _ ey
    have yh:y≤hi:=le_max' _ _ ey
    by_cases l:y=lo
    · simp [l]
    by_cases h:y=hi
    · simp [h]
    exfalso
    have all:=uniform lo low hi high
    have eq:=uniform lo low y ey
    apply color
    rcases lt_or_gt_of_ne dif with lt|gt
    · have le:z≤hi:=by
        by_contra! nope
        exact gap hi (roots high) (by simp [min_eq_left lt.le,max_eq_right lt.le];omega)
      have a:=mono lt.le;have b:=mono le;omega
    · have le:lo≤z:=by
        by_contra! nope
        exact gap lo (roots low) (by simp [min_eq_right gt.le,max_eq_left gt.le];omega)
      have a:=mono le;have b:=mono gt.le;omega
  exact (card_le_card subset).trans Finset.card_le_two

/-- Counting all ordered pairs by their earlier endpoint. -/
theorem future_pairs (E : Finset Nat) (date : Nat→Nat) :
    E.card^2 ≤ 2*∑x∈E,(E.filter (fun y=>date x≤date y)).card := by
  classical
  let F := fun (x y : Nat) => if date x≤date y then (1:Nat) else 0
  have split (x y:Nat) : (1:Nat)≤F x y+F y x:=by
    unfold F
    split_ifs <;> omega
  have total:=sum_le_sum (s:=E) fun x _=>sum_le_sum (s:=E) fun y _=>split x y
  have reverse : (∑ x∈E, ∑ y∈E, F y x) = ∑ x∈E, ∑ y∈E, F x y := sum_comm
  have count (x:Nat) : (∑y∈E,F x y)=(E.filter (fun y=>date x≤date y)).card := by
    simp [F]
  simp only [sum_add_distrib] at total
  rw [reverse] at total
  simp only [count] at total
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at total
  simpa only [pow_two,two_mul] using total

/-- The site of every earlier event must still visit every not-yet-charged
member of that packet. Distinct packets partition physical identities. -/
theorem exposure_squares {α : Type*} [DecidableEq α] (Y : Finset Nat)
    (packet : Nat→α) (date : Nat→Nat) (roots : Nat→Finset Nat) (rows : Finset Nat)
    (actual : ∀x∈Y,date x∈rows)
    (wait : ∀x∈Y,∀y∈Y,packet x=packet y → date x≤date y → y∈roots (date x))
    (cap : ∀p∈Y.image packet,∀t∈rows,(Y.filter (fun x=>packet x=p ∧ date x=t)).card≤2) :
    (∑p∈Y.image packet,(Y.filter (fun x=>packet x=p)).card^2) ≤ 4*∑t∈rows,(roots t).card := by
  classical
  let E := fun p=>Y.filter (fun x=>packet x=p)
  let charge := fun (p:α) (t:Nat) => ((roots t).filter (fun y=>y∈E p)).card
  have perPacket (p:α) (pm:p∈Y.image packet) : (E p).card^2 ≤ 4*∑t∈rows,charge p t := by
    have count:=future_pairs (E p) date
    have le (x) (xm:x∈E p) : ((E p).filter (fun y=>date x≤date y)).card ≤ charge p (date x) := by
      apply card_le_card
      intro y ym
      obtain ⟨ey,order⟩:=mem_filter.mp ym
      have xx:=mem_filter.mp xm
      have yy:=mem_filter.mp ey
      exact mem_filter.mpr ⟨wait x xx.1 y yy.1 (xx.2.trans yy.2.symm) order,ey⟩
    have first:=sum_le_sum le
    have eDates : ∀x∈E p,date x∈rows := fun x xm=>actual x (mem_filter.mp xm).1
    have untie : (∑x∈E p,charge p (date x)) =
        ∑t∈rows,((E p).filter (fun x=>date x=t)).card*charge p t := by
      rw [←sum_fiberwise_of_maps_to eDates]
      apply sum_congr rfl
      intro t tm
      have eq:=sum_congr (s₁:=(E p).filter (fun x=>date x=t)) rfl fun x xm=>
        congrArg (charge p) (mem_filter.mp xm).2
      simpa using eq
    have width (t) (tm:t∈rows) : ((E p).filter (fun x=>date x=t)).card≤2 := by
      simpa only [E,filter_filter] using cap p pm t tm
    have second:=sum_le_sum (fun t tm=>Nat.mul_le_mul_right (charge p t) (width t tm))
    rw [←Finset.mul_sum,←untie] at second
    omega
  have summed:=sum_le_sum perPacket
  rw [←Finset.mul_sum,Finset.sum_comm] at summed
  have actualRow (t) (_:t∈rows) : (∑p∈Y.image packet,charge p t)≤(roots t).card := by
    let U:=(roots t)∩Y
    have equiv (p:α) : charge p t=(U.filter (fun y=>packet y=p)).card := by
      apply congrArg Finset.card
      ext y
      simp [U,E,and_assoc]
    simp only [equiv]
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans (card_le_card inter_subset_left)
  exact summed.trans (Nat.mul_le_mul_left _ (sum_le_sum actualRow))

#print axioms crossing_at_an_end
#print axioms exposure_squares
end
end SplayLaminar.Packet
