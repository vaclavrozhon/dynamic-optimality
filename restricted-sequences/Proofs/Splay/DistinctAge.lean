module
public import Mathlib

/-! Squares of finite column multiplicities are paid by the first moment of
distinct nonnegative round indices. The resulting mixed lag estimate has
no separate bound depending on the longest cohort. -/
@[expose] public section
namespace SplayRoundAge
set_option autoImplicit false

theorem distinct_sum (S : Finset ℕ) : S.card^2 ≤ 2*(∑a∈S,(1+a)) := by
  refine Finset.induction_on_max (motive:=fun U : Finset ℕ=>U.card^2≤2*(∑a∈U,(1+a))) S (by simp) ?_
  intro a U greatest ih
  have fresh : a∉U := fun mem=>Nat.lt_irrefl _ (greatest _ mem)
  have len : U.card≤a := by
    calc
      _ ≤ (Finset.range a).card := Finset.card_le_card (fun u hu=>Finset.mem_range.mpr (greatest u hu))
      _ = _ := Finset.card_range _
  rw [Finset.card_insert_of_notMem fresh,Finset.sum_insert fresh]
  nlinarith only [ih,len]

theorem square_fibers {X Y : Type*} [DecidableEq Y] (S : Finset X) (C : Finset Y)
    (owner : X→Y) (age : X→ℕ) (cover : ∀x∈S,owner x∈C)
    (unique : ∀x∈S,∀y∈S,owner x=owner y → age x=age y → x=y) :
    (∑c∈C,(S.filter (fun x=>owner x=c)).card^2) ≤ 2*(∑ x ∈ S, (1+age x)) := by
  classical
  let E := fun (c : Y)=>S.filter (fun x=>owner x=c)
  have each (c : Y) : (E c).card^2 ≤ 2*(∑x∈E c,(1+age x)) := by
    have inj : Set.InjOn age (↑(E c) : Set X) := by
      intro x hx y hy eq
      obtain ⟨xs,xc⟩ := Finset.mem_filter.mp hx
      obtain ⟨ys,yc⟩ := Finset.mem_filter.mp hy
      exact unique _ xs _ ys (xc.trans yc.symm) eq
    have cost := distinct_sum ((E c).image age)
    rw [Finset.card_image_of_injOn inj,Finset.sum_image (fun _ a _ b=>inj a b)] at cost
    exact cost
  have charge := Finset.sum_le_sum (s:=C) (fun c _=>each c)
  rw [←Finset.mul_sum] at charge
  have split := Finset.sum_fiberwise_of_maps_to (fun x hx=>cover x hx) (fun x=>1+age x)
  exact charge.trans_eq (congrArg (2*·) split)

theorem mixed_lag {Y : Type*} (C : Finset Y) (m lag : Y→ℕ) :
    2*(∑e∈C,(m e*(lag e).sqrt)) ≤ (∑e∈C,m e^2)+(∑e∈C,lag e) := by
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  have amgm := two_mul_le_add_sq (m e) (lag e).sqrt
  have root := Nat.sqrt_le' (lag e)
  nlinarith only [amgm,root]

end SplayRoundAge
