import SplayTraversal.PostorderSparseBatchPrice
import SplayTraversal.PostorderRanks
import SplayTraversal.PostorderInvoice

/-! Physical, per-batch comparison summed over actual request ranks. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree Finset Mixed
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem physical_floor {n:Nat} {w v:Fin n→Nat} (S:Schedule v)
    (ord:∀i j,w i < w j ↔ v i < v j) (i:Fin n) : low w (S.batch i)≤w i := by
  by_cases first:(S.batch i).val=0
  · rw [low_zero first];omega
  obtain ⟨m,mr,eq⟩:=low_attained (w:=w) (Nat.pos_of_ne_zero first)
  have small: v m < v i:=S.before_batch mr
  have trueSmall: w m < w i:=(ord m i).2 small
  omega

theorem sparse_inside_sum : ∃C:Nat,∀{n}(T:BinaryTree Nat)(w v:Fin n→Nat)(S:Schedule v),
    (∀i j,w i < w j ↔ v i < v j)→T.IsBST→(∀i,w i∈T)→
      (∑i,(aboveFloor T w (low w (S.batch i)) i).card)≤C*((names T w).card+
        ∑i,(belowFloor T w (low w (S.batch i)) i).card) := by
  obtain ⟨C,price⟩:=sparse_group_price
  refine ⟨C,?_⟩
  intro n T w v S ord bst has
  have reflected {i j: Fin n} (t:v i≤v j) : w i≤w j :=
    le_of_not_gt (fun bad=>t.not_gt ((ord j i).1 bad))
  have group (r:Fin n) (rc:Record v r) :
      (∑j,(aboveFloor T w (low w (S.batch (S.stepDate r j))) (S.stepDate r j)).card) ≤
        C*((bankNames T w (low w r) (w r)).card+
          ∑j,(belowFloor T w (low w (S.batch (S.stepDate r j))) (S.stepDate r j)).card) := by
    let d:=S.stepDate r
    have cap(j:Fin (v r+1-low v r)):w (d j)≤w r:= reflected (by
      change v (S.stepDate r j)≤_;rw [S.step_value];omega)
    have dec:StrictAnti (w ∘ d):=by
      intro j k jk
      apply (ord (d k) (d j)).2
      change v (S.stepDate r k)<v (S.stepDate r j)
      rw [S.step_value,S.step_value]
      have h:=k.isLt;change j.val < k.val at jk;omega
    have actual:Physical.Record.BatchRows w r d:=by
      refine ⟨fun j j0=>S.step_zero j0,?_⟩
      intro j k eq
      obtain ⟨earlier,gap⟩:=S.step_down rc eq
      refine ⟨earlier,dec (show j < k by exact show j.val < k.val by omega),?_⟩
      exact fun i pj ji=>(cap j).trans ((ord r i).2 (gap i pj ji)).le
    have lowBound(j:Fin (v r+1-low v r)):low w r≤w (d j):=by
      have ini:=physical_floor S ord (d j)
      change low w (S.batch (S.stepDate r j))≤_ at ini
      rwa [S.step_batch rc] at ini
    simp only [S.step_batch rc]
    exact price T w r d (low w r) actual bst has dec lowBound cap
  have total:=sum_le_sum (s:=records v) (fun r rm=>group r (mem_filter.1 rm).2)
  rw [S.batch_invoice (fun i=>(aboveFloor T w (low w (S.batch i)) i).card),←mul_sum,sum_add_distrib,
    S.batch_invoice (fun i=>(belowFloor T w (low w (S.batch i)) i).card)] at total
  exact total.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (physical_band_sum w (names T w) (records v)) _))

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.sparse_inside_sum
