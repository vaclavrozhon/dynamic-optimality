import SplayLaminar.MixedLossSites

namespace SplayLaminar.Mixed.Execution.RawLoss
open SplayLaminar.Preorder BinaryTree SplayTree Finset
noncomputable section
variable {H : SplayLaminar.Mixed.Execution}

theorem between_receipts {s t : H.RawLoss} {e : Nat}
    (old : s.donor.val < e) (active : e ≤ t.receipt.val)
    (early : t.receipt < s.receipt)
    (left : min (H.word s.receipt) s.name ≤ t.name)
    (right : t.name ≤ max (H.word s.receipt) s.name) : False :=
  s.next.sleeping_cone s.lost (old.trans_le active : s.donor<t.receipt) early left right t.next.second

theorem alternating_impossible {a b c d : H.RawLoss} {e : Nat}
    (snapshot : ∀ (s : H.RawLoss), s ∈ [a,b,c,d] → s.donor.val < e ∧ e ≤ s.receipt.val)
    (ab:a.name<b.name) (bc:b.name<c.name) (cd:c.name<d.name)
    (before : (c.receipt<b.receipt ∧ c.receipt<d.receipt) ∨
              (b.receipt<a.receipt ∧ b.receipt<c.receipt))
    (shore : (H.word a.receipt≤b.name ∧ H.word c.receipt≤b.name ∧
              H.word b.receipt≤c.name ∧ H.word d.receipt≤c.name) ∨
             (b.name≤H.word a.receipt ∧ b.name≤H.word c.receipt ∧
              c.name≤H.word b.receipt ∧ c.name≤H.word d.receipt)) : False := by
  have A:=snapshot a (by simp)
  have B:=snapshot b (by simp)
  have C:=snapshot c (by simp)
  have D:=snapshot d (by simp)
  rcases before with order|order <;> rcases shore with face|face
  · exact between_receipts D.1 C.2 order.2 (by omega) (by omega)
  · exact between_receipts B.1 C.2 order.1 (by omega) (by omega)
  · exact between_receipts C.1 B.2 order.2 (by omega) (by omega)
  · exact between_receipts A.1 B.2 order.1 (by omega) (by omega)

end
end SplayLaminar.Mixed.Execution.RawLoss
#print axioms SplayLaminar.Mixed.Execution.RawLoss.alternating_impossible
