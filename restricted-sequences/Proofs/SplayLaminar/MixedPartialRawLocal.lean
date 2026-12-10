import SplayLaminar.MixedPartialRawPorts
import SplayLaminar.MixedPartialCone

/-! On a fixed real donor row, a projected cell contains at most one
local receiving request. Two more genuine losses can enter the cell
from its two exterior sides. The target itself can be an unqueried rank. -/
namespace SplayLaminar.Mixed.PartialExecution.RawLoss
open BinaryTree SplayTree SplayOrdinary Finset
variable {E:PartialExecution}
theorem side_injective {s t:E.RawLoss} {h:Nat} (d:s.donor=t.donor)
    (side:(E.word s.receipt ≤ h ∧ E.word t.receipt ≤ h ∧ h ≤ s.name ∧ h ≤ t.name) ∨
          (s.name ≤ h ∧ t.name ≤ h ∧ h ≤ E.word s.receipt ∧ h ≤ E.word t.receipt)) : s=t := by
  have next:E.Recontact s.donor t.receipt t.name:=d ▸ t.next
  have loss:E.Lost s.donor t.name:=d ▸ t.lost
  exact donor_name_injective d (s.next.same_outer_side next s.lost loss side)
end SplayLaminar.Mixed.PartialExecution.RawLoss

namespace SplayLaminar.Mixed.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Preorder (request_in color color_mono whole_convex)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece all owner_spec owner_eq typed)
open SplayLaminar.Mixed.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable

private def region (a b:Nat) : Fin 3 := if a<b then 0 else if a=b then 1 else 2

private theorem split3 {a b c:Nat} (eq:region a c=region b c) :
    (a<c ∧ b<c) ∨ (a=c ∧ b=c) ∨ (c<a ∧ c<b) := by
  unfold region at eq
  split_ifs at eq <;> norm_num at eq <;> omega

def localBill (E:PartialExecution) (pos:0<E.dates) (s:E.RawLoss) :
    (Σ _:Fin E.dates,Nat)×Fin 3 :=
  (⟨s.donor,portColor E pos s.donor s.name⟩,
    region (portColor E pos s.donor (E.word s.receipt)) (portColor E pos s.donor s.name))

theorem local_card (E:PartialExecution) (pos:0<E.dates) :
    E.localSites.card ≤ 3*((all E.input).map (projectedFine E pos)).sum := by
  have inj:Set.InjOn (localBill E pos) (↑E.localSites):=by
    intro s sm t tm bill
    have D:s.donor=t.donor:=congrArg (fun z:((Σ _:Fin E.dates,Nat)×Fin 3)=>z.1.1) bill
    let F:=portColor E pos s.donor
    have eq:F s.name=F t.name:=by
      have vals:=congrArg (fun z:((Σ _:Fin E.dates,Nat)×Fin 3)=>z.1.2) bill
      change portColor E pos s.donor s.name=portColor E pos t.donor t.name at vals
      rwa [←D] at vals
    have sphere:region (F (E.word s.receipt)) (F s.name)=region (F (E.word t.receipt)) (F s.name):=by
      have w:=congrArg Prod.snd bill
      change region (portColor E pos s.donor (E.word s.receipt)) _ = region (portColor E pos t.donor (E.word t.receipt)) _ at w
      rw [←D] at w;exact w.trans (congrArg (region _) eq.symm)
    have monot:Monotone F:=port_mono _ _ _
    rcases split3 sphere with left|mid|right
    · have a:=lt_of_not_ge (fun le=>(left.1.not_ge (monot le)):s.name≤E.word s.receipt→False)
      have b:=lt_of_not_ge (fun le=>(left.2.not_ge (monot le)):s.name≤E.word t.receipt→False)
      have c:E.word s.receipt<t.name:=lt_of_not_ge (fun le=>left.1.not_ge (eq ▸ monot le))
      have d:E.word t.receipt<t.name:=lt_of_not_ge (fun le=>left.2.not_ge (eq ▸ monot le))
      exact RawLoss.side_injective D (.inl ⟨le_min a.le c.le,le_min b.le d.le,min_le_left ..,min_le_right ..⟩)
    · have x:E.word s.receipt=E.word t.receipt:=by
        have w:=mid.1.trans mid.2.symm
        change color (Preorder.Retained.keys (donorPiece E s.donor).top) (E.project pos (E.word s.receipt)) =
          color (Preorder.Retained.keys (donorPiece E s.donor).top) (E.project pos (E.word t.receipt)) at w
        rw [E.project_fixed,E.project_fixed] at w
        exact (SplayLaminar.Preorder.Retained.own_color (local_source sm)).1 w
      have date:=E.skeleton.word_injective x
      have next:E.Recontact s.donor s.receipt t.name:=by rw [D,date];exact t.next
      exact RawLoss.donor_name_injective D (s.next.one_loser_per_row_pair next s.lost (D ▸ t.lost))
    · have a:s.name<E.word s.receipt:=lt_of_not_ge (fun le=>right.1.not_ge (monot le))
      have b:s.name<E.word t.receipt:=lt_of_not_ge (fun le=>right.2.not_ge (monot le))
      have c:t.name<E.word s.receipt:=lt_of_not_ge (fun le=>right.1.not_ge (eq ▸ monot le))
      have d:t.name<E.word t.receipt:=lt_of_not_ge (fun le=>right.2.not_ge (eq ▸ monot le))
      exact RawLoss.side_injective D (.inr ⟨le_max_left ..,le_max_right ..,max_le a.le c.le,max_le b.le d.le⟩)
  have card:=card_le_card_of_injOn (t:=ports E pos ×ˢ (univ:Finset (Fin 3))) (localBill E pos)
    (fun s (_:s∈E.localSites)=>mem_product.2 ⟨in_ports E pos s,mem_univ _⟩) inj
  simpa only [card_product,card_univ,Fintype.card_fin,ports_card,Nat.mul_comm] using card

#print axioms local_card
end
end SplayLaminar.Mixed.PartialExecution.Retained
