import Splay.SummableLag
import Mathlib.Tactic

/-! A weak square-tail estimate on literal receipts gives a fourth-root
moment with an absolute constant, without a logarithm of the duration. -/
namespace DequeSplay.Relaxed.Trace.Summable
open Finset
noncomputable section

private theorem square_tail_sum (v : ℕ→ℕ) (B : ℕ)
    (tail : ∀i, (i+1)*(i+1)*v i ≤ B) (n : ℕ) :
    (n+1)*(∑ i∈range n,v i) ≤ 2*B*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let m := n+1
    let A := ∑ i∈range n,v i
    have old : m*A ≤ 2*B*n := ih
    have new : m*m*v n ≤ B := tail n
    have pos : 0 < m := Nat.succ_pos _
    have one : m*v n ≤ m*m*v n :=
      Nat.mul_le_mul_right _ (by nlinarith only [Nat.mul_le_mul_left m (show 1 ≤ m from pos)])
    have paid := Nat.mul_le_mul_left (m+1) old
    have additional : m*(m+1)*v n≤2*B := by nlinarith only [one,new]
    rw [sum_range_succ]
    apply Nat.le_of_mul_le_mul_left (c:=m) _ pos
    change m*((m+1)*(A+v n)) ≤ m*(2*B*m)
    calc
      _ = (m+1)*(m*A)+m*(m+1)*v n := by ring
      _ ≤ (m+1)*(2*B*n)+2*B := Nat.add_le_add paid additional
      _ = _ := by dsimp [m]; ring

/-- Count a nonnegative integral weight by its positive integer layers. -/
private theorem sum_layers {α : Type*} (S : Finset α) (f : α→ℕ) (N : ℕ)
    (bounded : ∀x∈S,f x≤N) :
    (∑ x∈S,f x) = ∑i∈range N,(S.filter (fun x=>i+1≤f x)).card := by
  classical
  have per (x : α) (hx : x∈S) :
      f x=∑i∈range N,if i+1≤f x then 1 else 0 := by
    rw [←sum_filter]
    have same : (range N).filter (fun i=>i+1≤f x)=range (f x) := by
      ext i
      simp only [mem_filter,mem_range]
      have bound := bounded x hx
      omega
    rw [same]; simp
  calc
    _ = ∑x∈S,∑i∈range N,if i+1≤f x then 1 else 0 := sum_congr rfl per
    _ = _ := by rw [sum_comm]; simp only [card_filter]

/-- Fourth-root lag of every true durable receipt. -/
theorem lag_fourth_moment {κ : ℕ} (H : Trace κ) :
    (∑e : H.Receipt,e.trueLag.sqrt.sqrt) ≤ 2000004*volume H := by
  classical
  let f (e : H.Receipt) := e.trueLag.sqrt.sqrt
  let N := ∑ e : H.Receipt,f e
  let counts (i : ℕ) := (Finset.univ.filter (fun e:H.Receipt=>i+1≤f e)).card
  have cnt (i : ℕ) : (i+1)*(i+1)*counts i ≤ 1000002*volume H := by
    let m := i+1
    have sub : Finset.univ.filter (fun e:H.Receipt=>i+1≤f e) ⊆ long H (m*m) := by
      intro e he
      have hm : m≤e.trueLag.sqrt.sqrt := (mem_filter.mp he).2
      have hsq : m*m≤e.trueLag.sqrt := (Nat.mul_le_mul hm hm).trans (by simpa only [pow_two] using Nat.sqrt_le' _)
      exact mem_filter.mpr ⟨mem_univ _, (Nat.mul_le_mul hsq hsq).trans (by simpa only [pow_two] using Nat.sqrt_le' _)⟩
    exact (Nat.mul_le_mul_left (m*m) (card_le_card sub)).trans (lag_tail H (m*m) (by dsimp [m];positivity))
  have layer := sum_layers Finset.univ f N (fun e _=>Finset.single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ e))
  have bound := square_tail_sum counts (1000002*volume H) cnt N
  change (N+1)*(∑i∈range N,counts i) ≤ _ at bound
  change N=∑i∈range N,counts i at layer
  rw [←layer] at bound
  change N≤_
  calc
    N ≤ 2*(1000002*volume H) := by
      apply Nat.le_of_mul_le_mul_left (c:=N+1) _ (Nat.succ_pos _)
      nlinarith only [bound,Nat.zero_le (volume H)]
    _ = _ := by ring

#print axioms lag_fourth_moment
end
end DequeSplay.Relaxed.Trace.Summable
