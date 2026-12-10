import SplayLaminar.HarmonicPairMarks

/-! Finite dyadic substitute for reciprocal color multiplicity.
No real-valued potentials or analytic approximation are used. -/
namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe DequeSplay DequeSplay.RightCompiler Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def dyadic (height d : Nat) := 2^(height-d)

theorem dyadic_sum (h : Nat) : ∑d∈range (h+1),dyadic h d < 2*2^h := by
  induction h with
  | zero=>decide
  | succ h ih=>
    rw [sum_range_succ]
    have dbl (d:Nat) (mem:d∈range (h+1)) : dyadic (h+1) d=2*dyadic h d := by
      have le:d≤h:=Nat.le_of_lt_succ (mem_range.1 mem)
      unfold dyadic
      rw [show h+1-d=(h-d)+1 from by omega,pow_succ,Nat.mul_comm]
    rw [sum_congr rfl dbl,←mul_sum]
    simp only [dyadic,Nat.sub_self,pow_zero,Nat.pow_succ] at *
    omega

private theorem scale_exists (h m : Nat) (pos:0 < m) (cap:m≤2^h) :
    ∃d∈range (h+1), m≤2^d ∧ 2^h≤2*dyadic h d*m := by
  let d:=min h (m.log2+1)
  have dh : d≤h := min_le_left ..;have dm : d≤ m.log2+1 := min_le_right ..
  have actual : m≤2^d := by
    rcases le_total h (m.log2+1) with left|right
    · simpa [d,min_eq_left left] using cap
    · rw [show d=m.log2+1 from min_eq_right right]
      exact (Nat.lt_log2_self (n:=m)).le
  have twice : 2^d≤2*m := by
    have p:=Nat.pow_le_pow_right (by decide : 0<2) dm
    rw [pow_succ] at p
    have q:=Nat.log2_self_le pos.ne'
    omega
  refine ⟨d,mem_range.2 (Nat.lt_succ_of_le dh),actual,?_⟩
  have total : 2^h=dyadic h d*2^d := by
    unfold dyadic
    rw [←pow_add,Nat.sub_add_cancel dh]
  calc 2^h = _ := total
       _ ≤ dyadic h d*(2*m) := Nat.mul_le_mul_left _ twice
       _ = _ := by ring

theorem dyadic_price (m marks h : Nat) (small : m≤2^h) (pos : 0 < m) (bill : m≤3*marks) :
    2^h ≤ 6*∑d∈range (h+1),dyadic h d*(if m≤2^d then marks else 0) := by
  obtain ⟨d,dm,covered,good⟩:=scale_exists h m pos small
  have here:=Finset.single_le_sum (s:=range (h+1)) (f:=fun j=>dyadic h j*(if m≤2^j then marks else 0))
    (fun _ _=>Nat.zero_le _) dm
  rw [ite_eq_left covered] at here
  have budget:=Nat.mul_le_mul_left (2*dyadic h d) bill
  exact (good.trans budget).trans (by nlinarith only [here])

theorem fee_freqs (f:Nat→Nat) (C:Finset Nat) (keep:Nat→Bool) (xs:List Nat) :
    (∑c∈C,if keep c then freq f c xs else 0) ≤ (xs.filter (keep ∘ f)).length := by
  induction xs with
  | nil => simp [freq]
  | cons x xs ih =>
    have delta (c:Nat) :
        (if keep c then freq f c (x::xs) else 0) =
        (if keep c then freq f c xs else 0)+(if f x=c ∧ keep (f x)=true then 1 else 0) := by
      by_cases name:f x=c
      · subst c
        cases h:keep (f x) <;> simp [h,freq,Nat.add_comm]
      · cases h:keep c <;> simp [h,freq,name]
    rw [sum_congr rfl (fun c _=>delta c),sum_add_distrib]
    simp only [Function.comp_def] at ih
    cases hx:keep (f x) with
    | false=>simp [hx,Function.comp_def,ih]
    | true=>
      simp only [hx,and_true,Function.comp_def,List.filter_cons,ite_true,List.length_cons]
      have bound : (∑c∈C,if f x=c then 1 else 0)≤1 :=by
        by_cases mem:f x∈C <;> simp [mem]
      omega

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.dyadic_price
