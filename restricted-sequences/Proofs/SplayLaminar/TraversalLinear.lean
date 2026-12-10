import SplayLaminar.LossRawBound
import SplayLaminar.GeometricPhysical
import SplayLaminar.LossVolume

/-! The three tariffs and the native visit-to-loss estimate leave a quarter
of the visit volume on the left. All parameters are absolute integers. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Execution
noncomputable section
attribute [local irreducible] colorScale

def tariffCoefficient (scale:Nat→Nat) : Nat := 212+2048*8193+2057*scale 96

scoped notation "traversalCoefficient" => tariffCoefficient Execution.colorScale

private theorem absorb (n T L K J S:Nat)
    (visits:T ≤ 49*n+4*L)
    (losses:16*L ≤ 16*n+6*16*K+4*(16*16)*J+T)
    (fine:96*K ≤ (2057*S)*n+T)
    (table:4096*J ≤ 2*4096*(1+2*4096)*n+4*T) :
    T ≤ (212+2048*8193+2057*S)*n := by
  rw [Nat.add_mul,Nat.mul_assoc 2057 S n]
  rw [Nat.mul_assoc 2057 S n] at fine
  omega

private theorem tariffs (n T L K J:Nat) (scale:Nat→Nat)
    (visits:T ≤ 49*n+4*L)
    (losses:∀q:Nat,0<q → q*L ≤ q*n+6*q*K+4*(q*q)*J+T)
    (fine:∀e:Nat,1≤e → e*K ≤ (2057*scale e)*n+T)
    (table:∀k:Nat,0<k → k*J ≤ 2*k*(1+2*k)*n+4*T) :
    T ≤ tariffCoefficient scale*n :=
  absorb n T L K J (scale 96) visits (losses 16 (by decide)) (fine 96 (by decide)) (table 4096 (by decide))

private theorem visit_price (H:Execution) : H.rowCost H.allRows ≤ 49*H.dates+4*(∑j:Fin H.dates,(H.lossReceipts j).card) := H.cost_of_loss_receipts
private theorem raw_price (H:Execution) : ∀q:Nat,0<q → q*(∑j:Fin H.dates,(H.lossReceipts j).card) ≤ q*H.dates+6*q*((all H.input).map (fine H)).sum+4*(q*q)*(∑j∈range (levels H),((layout H).marks j).card)+H.rowCost H.allRows := raw_bound H
private theorem fine_price (H:Execution) : ∀e:Nat,1≤e → e*((all H.input).map (fine H)).sum ≤ (2057*colorScale e)*H.dates+H.rowCost H.allRows := fine_sum H
private theorem mark_price (H:Execution) : ∀k:Nat,0<k → k*(∑j∈range (levels H),((layout H).marks j).card) ≤ 2*k*(1+2*k)*H.dates+4*H.rowCost H.allRows := mark_sum H
theorem ordinary_at_coefficient (H:Execution) : H.rowCost H.allRows ≤ tariffCoefficient colorScale*H.dates :=
  @tariffs H.dates (H.rowCost H.allRows) (∑j:Fin H.dates,(H.lossReceipts j).card)
    ((all H.input).map (fine H)).sum (∑j∈range (levels H),((layout H).marks j).card) colorScale
    (visit_price H) (raw_price H) (fine_price H) (mark_price H)

private theorem tariff_positive (scale:Nat→Nat) : 0<tariffCoefficient scale :=
  Nat.add_pos_left (Nat.add_pos_left (by decide : 0<212) (2048*8193)) (2057*scale 96)

theorem coefficient_pos : 0<traversalCoefficient := tariff_positive colorScale

theorem ordinary_linear : ∃C:Nat,∀H:Execution,H.rowCost H.allRows ≤ C*H.dates :=
  ⟨traversalCoefficient,ordinary_at_coefficient⟩

end
end SplayLaminar.Preorder.Retained.Geometric
#print axioms SplayLaminar.Preorder.Retained.Geometric.ordinary_at_coefficient
#print axioms SplayLaminar.Preorder.Retained.Geometric.ordinary_linear
