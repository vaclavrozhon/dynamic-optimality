import SplayTraversal.MixedLedgerDefs

/-! Finite accounting for mixed-order Splay. A true child pays the charge
from just one of its parent's two sides. Each final physical visit is unique. -/
namespace SplayTraversal.Physical.Mixed
open SplayTree BinaryTree Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {t : BinaryTree Nat} {w : Fin n → Nat}

theorem terminal_sum (t : BinaryTree Nat) (w : Fin n → Nat) :
    (∑i, (terminal t w i).card) ≤ (names t w).card := by
  have dis : ∀i ∈ (univ : Finset (Fin n)), ∀j ∈ univ, i ≠ j →
      Disjoint (terminal t w i) (terminal t w j) := by
    intro i _ j _ ne
    apply disjoint_left.2
    intro y yi yj
    obtain ⟨ip,afterI⟩ := mem_filter.mp yi
    obtain ⟨jp,afterJ⟩ := mem_filter.mp yj
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact afterI j ij (List.mem_toFinset.1 jp)
    · exact afterJ i ji (List.mem_toFinset.1 ip)
  rw [←card_biUnion dis]
  apply card_le_card
  intro y ym
  obtain ⟨i,_,yi⟩ := mem_biUnion.mp ym
  exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp yi).1⟩

def direction : Bool → Dir
  | false => .L
  | true => .R

private theorem direction_inj : Function.Injective direction := by
  intro a b eq
  cases a <;> cases b <;> simp_all [direction]

def sidePrice (C : Calendar t w) (L : Fin n → Nat) (d : Dir) (i : Fin n) :=
  match C.child d i with
  | none => 1
  | some j => 2 * L j + 2

theorem sidePrice_sum (C : Calendar t w) (L : Fin n → Nat) :
    (∑i, (sidePrice C L .L i + sidePrice C L .R i)) ≤ 2*(∑i,L i)+3*n := by
  let F : Fin n × Bool → Option (Fin n) := fun p => C.child (direction p.2) p.1
  let weight (p : Fin n × Bool) (j : Fin n) := if F p = some j then 2 * L j + 1 else 0
  have one (p : Fin n × Bool) :
      sidePrice C L (direction p.2) p.1 = 1 + ∑j,weight p j := by
    cases h : C.child (direction p.2) p.1 with
    | none => simp [sidePrice,weight,F,h]
    | some v =>
      have eq : (∑j,weight p j) = 2*L v+1 := by
        rw [Finset.sum_eq_single v]
        · simp [weight,F,h]
        · intro j _ ne; simp [weight,F,h,Ne.symm ne]
        · simp
      rw [sidePrice,h,eq]
      exact (by omega : 2 * L v + 2 = 1 + (2 * L v + 1))
  have oneBill (j : Fin n) : (∑p,weight p j) ≤ 2*L j + 1 := by
    by_cases has : ∃p,F p = some j
    · obtain ⟨p,paid⟩ := has
      rw [Finset.sum_eq_single p]
      · simp [weight,paid]
      · intro a _ ne
        have fail : F a ≠ some j := by
          intro h
          obtain ⟨dir,idx⟩ := C.unique_child _ _ _ _ _ h paid
          exact ne (Prod.ext idx (direction_inj dir))
        simp [weight,fail]
      · simp
    · have free : ∀p,F p ≠ some j := by simpa using has
      simp [weight,free]
  have total : (∑p : Fin n × Bool,sidePrice C L (direction p.2) p.1) ≤ 2*(∑i,L i)+3*n := by
    simp_rw [one,Finset.sum_add_distrib]
    rw [sum_comm (f:=fun p j => weight p j)]
    have bill := sum_le_sum (s:=univ) (fun j _ => oneBill j)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at bill
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,smul_eq_mul,mul_one]
    omega
  simpa [Fintype.sum_prod_type,direction,add_comm] using total

end
end SplayTraversal.Physical.Mixed
#print axioms SplayTraversal.Physical.Mixed.sidePrice_sum
