import Splay.DistinctAge
import Splay.RelaxedObservation
import Splay.RelaxedLag

/-! A first age moment on a selected relaxed observation set bounds both
the residual square-root lag and the square-root age on that same set. -/
namespace DequeSplay.Relaxed.Trace.ResidentObservation
open Classical
noncomputable section
variable {κ : ℕ} {H : Trace κ}

def rightMultiplicity (E : Finset H.ResidentObservation) (e : H.Receipt) :=
  (E.filter (fun o=>o.right=e)).card

theorem right_square_of_age (E : Finset H.ResidentObservation) (age : H.ResidentObservation→ℕ)
    (separate : ∀o∈E,∀p∈E,o.right=p.right → age o=age p → o=p) :
    (∑e : H.Receipt,(rightMultiplicity E e)^2) ≤ 2*(∑o∈E,(1+age o)) :=
  SplayRoundAge.square_fibers E Finset.univ (fun o=>o.right) age
    (fun _ _=>Finset.mem_univ _) separate

theorem right_mixed_of_age (E : Finset H.ResidentObservation) (age : H.ResidentObservation→ℕ)
    (separate : ∀o∈E,∀p∈E,o.right=p.right → age o=age p → o=p) :
    2*(∑o∈E,o.right.trueLag.sqrt) ≤ 2*(∑o∈E,(1+age o))+
      200000*(κ+4)*(2*H.cost+(κ+1)*H.n) := by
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
    (Nat.add_le_add (right_square_of_age E age separate) H.all_lags_linear)

theorem lag_age_combined_of_budget (E : Finset H.ResidentObservation) (age : H.ResidentObservation→ℕ)
    (B : ℕ) (fund : (∑o∈E,(1+age o)) ≤ B*(H.cost+H.n))
    (separate : ∀o∈E,∀p∈E,o.right=p.right → age o=age p → o=p) :
    (∑o∈E,o.right.trueLag.sqrt)+(∑o∈E,(age o).sqrt) ≤
      (3*B+200000*(κ+4)*(κ+3))*(H.cost+H.n) := by
  have ages : (∑o∈E,(age o).sqrt) ≤ ∑o∈E,(1+age o) :=
    Finset.sum_le_sum (fun o _=>by have small:=Nat.sqrt_le_self (age o);omega)
  have lag := (right_mixed_of_age E age separate).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 fund) _)
  have compare : 2*H.cost+(κ+1)*H.n ≤ (κ+3)*(H.cost+H.n) := by
    nlinarith only [Nat.zero_le (κ*H.cost),Nat.zero_le H.cost,Nat.zero_le H.n]
  have loose := Nat.mul_le_mul_left (200000*(κ+4)) compare
  calc
    _ ≤ (2*(B*(H.cost+H.n))+200000*(κ+4)*((κ+3)*(H.cost+H.n)))+B*(H.cost+H.n) := by omega
    _ = _ := by ring

end
end DequeSplay.Relaxed.Trace.ResidentObservation
