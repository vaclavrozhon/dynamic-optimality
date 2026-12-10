import Geometry.TraversalLossReceipt
import SplayLaminar.GeometricPhysical

/-! Receipts on a single retained piece are paid by the two sides of
an actual donor cell. A receipt in the owning piece of its target is
also unique on that key across ingress from outside the piece. -/
namespace DequeTraversal.Trace
open BinaryTree SplayTree SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {A : Trace n} {H : Execution}

namespace Receipt
def inGetter (G : StaticSchedule A H) (s : A.Receipt) : Prop :=
  s.val.2 ∈ (Geometric.owner H.input (s.getter G)).top

def side (s : A.Receipt) := decide (A.src s.val.1 < s.val.2)

theorem port_info (G : StaticSchedule A H) (s : A.Receipt) (off : ¬ s.inGetter G) :
    s.farPort G ∈ (layout H).roots ∧
    (layout H).parent (s.farPort G) = s.getter G ∧
    s.val.2 ∈ (layout H).inside (s.farPort G) ∧
    s.val.1 < (layout H).cut (s.farPort G) ∧
    ((∀ z ∈ (layout H).inside (s.farPort G), A.src s.val.1 < z) ∨
     (∀ z ∈ (layout H).inside (s.farPort G), z < A.src s.val.1)) := by
  have facts := (branch_spec_of_member H (s.newDate G) (G.subtree s.gap.2.1)).resolve_left off
  refine ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,?_⟩
  change (∀ z ∈ (layout H).inside (s.farPort G), A.src (s.newDate G).val < z) ∨
    (∀ z ∈ (layout H).inside (s.farPort G), z < A.src (s.newDate G).val)
  rw [G.source]
  exact facts.2.2.2.2

theorem port_side (G : StaticSchedule A H) (s : A.Receipt) (off : ¬ s.inGetter G)
    {z : Nat} (zm : z ∈ (layout H).inside (s.farPort G)) :
    (s.side=true → A.src s.val.1 < z) ∧ (s.side=false → z < A.src s.val.1) := by
  have f := s.port_info G off
  rcases f.2.2.2.2 with l | r
  · have low := l _ f.2.2.1
    simp [side,low,l _ zm]
  · have high := r _ f.2.2.1
    simp [side,high.not_gt,r _ zm]

theorem equal_port (G : StaticSchedule A H) {s v : A.Receipt}
    (old : s.donor = v.donor) (left : ¬s.inGetter G) (right : ¬v.inGetter G)
    (port : s.farPort G = v.farPort G) (sign : s.side = v.side) : s=v := by
  have a := s.port_side G left (port ▸ (v.port_info G right).2.2.1)
  have b := v.port_side G right (port ▸ (s.port_info G left).2.2.1)
  rw [← sign] at b
  cases h : s.side with
  | false => exact common_side old (.inr ⟨a.2 h,b.2 h⟩)
  | true => exact common_side old (.inl ⟨a.1 h,b.1 h⟩)

theorem local_inj (G : StaticSchedule A H) {s v : A.Receipt}
    (si : s.giver G = s.getter G) (vi : v.giver G = v.getter G)
    (old : s.donor = v.donor) (sign : s.side = v.side)
    (cell : A.cellAt H s.donor s.val.2 = A.cellAt H v.donor v.val.2) : s=v := by
  have ce (t : A.Receipt) (same : t.giver G = t.getter G) :
      A.cellAt H t.donor t.val.2 =
        (if t.inGetter G then Sum.inl t.val.2 else Sum.inr (t.farPort G)) := by
    unfold cellAt inGetter farPort
    dsimp only
    rw [← same,t.old_frame G,t.key_old G]
    split <;> simp_all
  rw [ce s si,ce v vi] at cell
  split at cell <;> split at cell <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq]
  · exact same_donor_name old cell
  · exact equal_port G old (by assumption) (by assumption) cell sign

theorem own_name_inj (G : StaticSchedule A H) {s v : A.Receipt}
    (se : s.giver G ≠ s.getter G) (ve : v.giver G ≠ v.getter G)
    (si : s.inGetter G) (vi : v.inGetter G) (name : s.val.2 = v.val.2) : s=v := by
  let q := fun t : A.Receipt => Geometric.owner H.input (t.getter G)
  have qp (t : A.Receipt) : q t ∈ all H.input ∧ (q t).name = t.getter G :=
    by_root H ((trees H).owner_mem (t.newDate G))
  have a := owner_eq H.inputBST ⟨(qp s).1,si⟩
  have b := owner_eq H.inputBST ⟨(qp v).1,vi⟩
  have eq := (a.symm.trans (name ▸ b))
  have own := (qp s).2.symm.trans ((congrArg Piece.name eq).trans (qp v).2)
  have sc := (s.crosses G se).2.2.2
  have vc := (v.crosses G ve).2.2.2
  rw [← own] at vc
  exact same_cut name sc.1 sc.2 vc.1 vc.2
end Receipt

def localReceipts (G : StaticSchedule A H) :=
  (univ : Finset A.Receipt).filter fun s => s.giver G = s.getter G
def enteringNames (G : StaticSchedule A H) :=
  (univ : Finset A.Receipt).filter fun s => s.giver G ≠ s.getter G ∧ s.inGetter G

theorem localReceipts_card (G : StaticSchedule A H) :
    (localReceipts G).card ≤ 2*(A.cells H).card := by
  have pay : (localReceipts G).card ≤ ((A.cells H) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun s : A.Receipt => ((s.donor,A.cellAt H s.donor s.val.2),s.side))
    · intro s _
      exact mem_product.mpr ⟨s.old_cell G, mem_univ _⟩
    · intro s sm v vm e
      obtain ⟨c,h⟩ := Prod.mk.inj e
      obtain ⟨o,k⟩ := Prod.mk.inj c
      exact Receipt.local_inj G (mem_filter.mp sm).2 (mem_filter.mp vm).2 o h k
  simpa [Nat.mul_comm] using pay

theorem enteringNames_card (G : StaticSchedule A H) : (enteringNames G).card ≤ n := by
  apply le_trans (b:= (range n).card) _ (card_range n).le
  apply card_le_card_of_injOn (fun s : A.Receipt => s.val.2)
  · intro s _
    exact mem_range.mpr (A.hit_live s.gap.2.1).1
  · intro s sm v vm e
    have ⟨se,si⟩ := (mem_filter.mp sm).2
    have ⟨ve,vi⟩ := (mem_filter.mp vm).2
    exact Receipt.own_name_inj G se ve si vi e
end
end DequeTraversal.Trace
