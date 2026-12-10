import SplayLaminar.RightPhase
import Mathlib.Tactic

namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset Classical
noncomputable section
variable (H : Execution)

def ownTax (R : Finset Nat) (t : Nat) :=
  ((H.frames t).filter (fun y=>decide (H.old t y))).length+(H.discarded R t).card+2

theorem owners_le_dates (R : Finset Nat) (c : Nat) :
    (H.atomOwners R c).card ≤ H.atomDates (H.forkNames R) (H.rowsOf R) c := by
  apply card_le_card
  intro t tm
  obtain ⟨own,col⟩ := mem_filter.1 tm
  have valid := mem_range.1 (mem_filter.1 own).1
  have self : (H.row t).key∈(H.atDate t).hits := by
    rw [H.frame_shape valid]
    exact List.mem_append_right _ List.mem_cons_self
  exact mem_filter.2 ⟨own,mem_image.2 ⟨_,(H.mem_fresh valid).2 ⟨self,request_key _⟩,col⟩⟩

theorem own_tax_sum (S : Finset (Fin H.dates)) (R : Finset Nat) (c : Nat) :
    (∑i∈S,if i.val∈H.atomOwners R c then H.ownTax R i.val else 0) ≤
      H.atomHistory (H.forkNames R) (H.rowsOf R) c+H.atomRetirements (H.forkNames R) R c+
      2*H.atomDates (H.forkNames R) (H.rowsOf R) c := by
  let A := H.atomOwners R c
  let bill := fun t:Nat=>if t∈A then H.ownTax R t else 0
  have fit : A⊆range H.dates := fun _ m=>(mem_filter.1 (mem_filter.1 m).1).1
  calc
    _ ≤ ∑i : Fin H.dates,bill i.val := sum_le_sum_of_subset (subset_univ _)
    _ = ∑t∈A,H.ownTax R t := by
      rw [Fin.sum_univ_eq_sum_range]
      dsimp only [bill]
      rw [←sum_filter]
      have eq : (range H.dates).filter (·∈A)=A := by
        ext t;simp only [mem_filter];exact and_iff_right_of_imp (fun tm=>fit tm)
      rw [eq]
    _ ≤ _ := by
      unfold ownTax
      rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm A.card 2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (H.owners_le_dates R c)) _

#print axioms own_tax_sum
end
end SplayLaminar.Preorder.Execution
