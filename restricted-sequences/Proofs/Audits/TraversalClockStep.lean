module
public import Audits.TraversalDiagonalPrune

/-! A nonuniform first-row clock for a coefficient-one bottom cut. -/
@[expose] public section
namespace DequeTraversal.DiagonalPrune

private theorem sum_clock {T : Type} (P : Costs T) (B : List T) (D j : Nat)
    (h : ∀w∈B,P.inc w≤D*(P.size w+P.forks w*j)) :
    total B P.inc≤D*(total B P.size+total B P.forks*j) := by
  induction B with
  | nil => simp [total]
  | cons w B ih =>
    have e := h w List.mem_cons_self
    have r := ih (fun y m=>h y (List.mem_cons_of_mem w m))
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul] at *
    omega

theorem clock_step {T : Type} (P : Costs T) (D A : Nat) (g h : Nat→Nat) (active : Nat→Prop)
    (old : ∀w,P.inc w≤D*(P.size w+P.forks w*g (P.forks w)))
    (base : ∀w,¬active (P.forks w)→P.inc w≤A*P.size w)
    (price : P.price*(1+D)≤A)
    (gm : ∀{x y},x≤y→g x≤g y) (hm : ∀{x y},x≤y→h x≤h y)
    (desc : ∀n,active n→1≤g n ∧ g n<n ∧ h (g n)<h n) :
    ∀w,P.inc w≤A*(P.size w+P.forks w*h (P.forks w)) := by
  have solve : ∀d,∀w,P.forks w=d→P.inc w≤A*(P.size w+d*h d) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro w eq
      by_cases go : active d
      · obtain ⟨pos,shrink,down⟩ := desc d go
        obtain ⟨U,B,sz,hf,bud,all,cut⟩ := P.cut w (g d) pos (eq ▸ shrink)
        rw [eq] at hf bud cut
        have uh : P.forks U≤d := by rw [Nat.mul_add,Nat.mul_one] at hf;omega
        have field : P.forks U*g (P.forks U)≤d :=
          Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (gm uh) (Nat.le_succ _))) hf
        have high := Nat.le_trans (old U) (Nat.mul_le_mul_left _ (Nat.add_le_add_left field _))
        have top : P.price*(P.size U+d+P.inc U)≤A*(P.size U+d) := by
          have rel : P.size U+d+P.inc U≤(1+D)*(P.size U+d) := by
            rw [Nat.add_mul,Nat.one_mul];omega
          calc
            _ ≤ P.price*((1+D)*(P.size U+d)) := Nat.mul_le_mul_left _ rel
            _ = (P.price*(1+D))*(P.size U+d) := (Nat.mul_assoc _ _ _).symm
            _ ≤ _ := Nat.mul_le_mul_right _ price
        have costs := sum_clock P B A (h (g d)) (by
          intro y m
          have lt := all y m
          exact Nat.le_trans (ih (P.forks y) (by omega) y rfl)
            (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hm lt)) _)))
        have sum := Nat.le_trans costs (Nat.mul_le_mul_left A (Nat.add_le_add_left
          (Nat.mul_le_mul_right (h (g d)) bud) (total B P.size)))
        have whole := Nat.le_trans cut (Nat.add_le_add sum top)
        have step : d*h (g d)+d≤d*h d := by
          have pay := Nat.mul_le_mul_left d (show h (g d)+1≤h d by omega)
          rwa [Nat.mul_add,Nat.mul_one] at pay
        rw [←sz]
        have width : total B P.size+d*h (g d)+(P.size U+d)≤
          P.size U+total B P.size+d*h d := by omega
        exact Nat.le_trans (by simpa only [Nat.mul_add] using whole) (Nat.mul_le_mul_left A width)
      · have h := base w (eq ▸ go)
        exact Nat.le_trans h (Nat.mul_le_mul_left A (by omega))
  intro w;exact solve _ w rfl

#print axioms clock_step
end DequeTraversal.DiagonalPrune
