import Splay.ScalarMatching

/-! A bounded reciprocal potential pays one unit for every nonempty shallow
batch. This handles small batches uniformly before block compression. -/
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section

def credit (d x : ℕ) : ℚ := 16*(d:ℚ)^2/((d:ℚ)+x)

theorem credit_mono {d x y : ℕ} (pos : 0<d) (xy : y≤x) : credit d x≤credit d y := by
  unfold credit
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.add_le_add_left xy d)

theorem credit_zero_le (d x : ℕ) : 0≤credit d x := by unfold credit; positivity

theorem credit_cap {d : ℕ} (pos : 0<d) (x : ℕ) : credit d x≤16*d := by
  unfold credit
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (show 0≤(d:ℚ) by positivity) (show 0≤(x:ℚ) by positivity)]

private theorem cash {d h x y : ℕ} (dp : 0<d) (hp : 0<h) (bound : x≤d*h) (debit : h+2*y≤2*x) :
    2/(h:ℚ) ≤ credit d y-credit d x := by
  have dpos : 0<(d:ℚ) := by exact_mod_cast dp
  have hpos : 0<(h:ℚ) := by exact_mod_cast hp
  have unit : 1≤(h:ℚ) := by exact_mod_cast hp
  have amt : (x:ℚ)≤d*h := by exact_mod_cast bound
  have loss : (h:ℚ)+2*y≤2*x := by exact_mod_cast debit
  have tx : (x:ℚ)+d ≤ 2*d*h := by nlinarith [mul_le_mul_of_nonneg_left unit dpos.le]
  have ty : (y:ℚ)+d ≤ 2*d*h := by linarith
  have ident : credit d y-credit d x =
      16*(d:ℚ)^2*(x-y)/((d+y)*(d+x)) := by
    unfold credit
    field_simp; ring
  rw [ident]
  apply (div_le_div_iff₀ hpos (by positivity)).mpr
  calc
    2*(((d:ℚ)+y)*(d+x)) ≤ 2*((2*d*h)*(2*d*h)) := by
      gcongr <;> linarith
    _ ≤ 16*d^2*(x-y)*h := by
      have pay := mul_le_mul_of_nonneg_left (show (h:ℚ)≤2*(x-y) by linarith)
        (show 0≤8*(d:ℚ)^2*h by positivity)
      nlinarith

def totalCredit {n : ℕ} (A : Field n) (d t : ℕ) : ℚ := ∑j, credit d (A.depth t j)

theorem batch_gain {n d t h} {A : Field n} (B : Batch A d t h) (dp : 0<d) (hp : 0<h) :
    1+totalCredit A d t ≤ totalCredit A d (t+1) := by
  classical
  let front : Fin ((h+1)/2) → Fin h := fun i=>⟨i.val,by have := i.isLt; omega⟩
  let key := fun i=>B.p (front i)
  have inj : Function.Injective key := by
    intro i j eq
    have hf : front i=front j := B.pStrict.injective eq
    exact Fin.ext (congrArg (fun x : Fin h=>x.val) hf)
  let gain := fun j=>credit d (A.depth (t+1) j)-credit d (A.depth t j)
  have nonneg (j : Fin n) : 0≤gain j := sub_nonneg.mpr (credit_mono dp (A.depth_decreases t j))
  have pay (i : Fin ((h+1)/2)) : 2/(h:ℚ)≤gain (key i) := by
    apply cash dp hp (B.shallow (front i))
    have left := B.lost_count (front i)
    have ordered := A.depth_decreases t (B.p (front i))
    have limit := i.isLt
    change h-i.val ≤ _ at left
    change h+2*A.depth (t+1) (B.p (front i))≤2*A.depth t (B.p (front i))
    omega
  have somegain : (∑i : Fin ((h+1)/2), (2/(h:ℚ)))≤∑j:Fin n, gain j := by
    calc
      _ ≤ ∑i:Fin ((h+1)/2), gain (key i) := Finset.sum_le_sum (fun i _=>pay i)
      _ = ∑j∈univ.image key, gain j := (Finset.sum_image (f:=gain) (g:=key) (fun _ _ _ _ eq=>inj eq)).symm
      _ ≤ ∑j:Fin n, gain j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>nonneg j)
  have half : h≤2*((h+1)/2) := by omega
  have one : (1:ℚ)≤∑i : Fin ((h+1)/2), (2/(h:ℚ)) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by exact_mod_cast hp)).mpr
    simpa [mul_comm] using (show (h:ℚ)≤2*(((h+1)/2:ℕ):ℚ) by exact_mod_cast half)
  have bound := one.trans somegain
  unfold totalCredit
  simp only [gain,Finset.sum_sub_distrib] at bound
  linarith

end
end DequeSplay.ScalarMatching

