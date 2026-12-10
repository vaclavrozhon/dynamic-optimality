import SplaySplit.PerturbedContacts

/-! Physical cone interfaces of the loss calendar on real split branches.
The no-intermediate-contact statement needs only consecutive contacts;
exclusion of other contacts on the issuing row additionally needs a loss. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Physical.Transfer Finset
noncomputable section

namespace BranchTrace
variable {n : Nat} {H : BranchTrace n}

theorem Contact.return_source {i j : Fin n} {y : Nat} (c : H.Contact i j y) :
    H.query j ∈ cone (H.after i) y := by
  have inside := (cone_hit (H.bst j.castSucc) (H.present j) (visited_mem c.second)).1 c.second
  rwa [c.frozen j.castSucc c.lt le_rfl] at inside

theorem Contact.closed_region {i j k : Fin n} {y z : Nat} (c : H.Contact i j y)
    (time : i ≤ k) (member : z ∈ H.tree k.castSucc)
    (lower : min y (H.query j) ≤ z) (upper : z ≤ max y (H.query j)) :
    z ∈ cone (H.after i) y := by
  have yi : y ∈ H.tree i.castSucc := visited_mem c.first
  have zi := H.keys_antitone z (show i.castSucc ≤ k.castSucc from time) member
  exact cone_convex (H.after_bst i) ((H.after_member i).2 yi)
    c.return_source ((H.after_member i).2 zi) lower upper

theorem Contact.sleeping_cone {i j k : Fin n} {y z : Nat} (c : H.Contact i j y)
    (ik : i < k) (kj : k < j) (lower : min y (H.query j) ≤ z)
    (upper : z ≤ max y (H.query j)) : ¬H.Seen k z := by
  intro seen
  exact c.no_other ik kj (c.closed_region ik.le (visited_mem seen) lower upper) seen

theorem Contact.donor_cone {i j : Fin n} {y z : Nat} (c : H.Contact i j y)
    (loss : H.Lost i y) (seen : H.Seen i z) (lower : min y (H.query j) ≤ z)
    (upper : z ≤ max y (H.query j)) : z = y := by
  by_contra different
  exact (H.packing i).loss_excludes_cohit (H.path i) (H.bst i.castSucc) (H.present i) loss seen different
    (c.closed_region le_rfl (visited_mem seen) lower upper)

theorem Contact.same_outer_side {i j l : Fin n} {z y boundary : Nat}
    (a : H.Contact i j z) (b : H.Contact i l y) (za : H.Lost i z) (yb : H.Lost i y)
    (side : (H.query j ≤ boundary ∧ H.query l ≤ boundary ∧ boundary ≤ z ∧ boundary ≤ y) ∨
      (z ≤ boundary ∧ y ≤ boundary ∧ boundary ≤ H.query j ∧ boundary ≤ H.query l)) : z = y := by
  rcases le_total z y with zy | yz <;> rcases side with near | far
  · exact b.donor_cone yb a.first (by omega) (by omega)
  · exact (a.donor_cone za b.first (by omega) (by omega)).symm
  · exact (a.donor_cone za b.first (by omega) (by omega)).symm
  · exact b.donor_cone yb a.first (by omega) (by omega)

theorem Contact.inner_order {i j k : Fin n} {x y boundary : Nat}
    (a : H.Contact i j x) (ik : i < k) (kj : k < j) (seen : H.Seen k y) :
    (H.query j ≤ boundary → boundary ≤ y → x < y) ∧
      (boundary ≤ H.query j → y ≤ boundary → y < x) := by
  constructor <;> intro lower upper <;> by_contra! bad
  · exact a.sleeping_cone ik kj (by omega) (by omega) seen
  · exact a.sleeping_cone ik kj (by omega) (by omega) seen

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.Contact.sleeping_cone
#print axioms SplaySplit.Perturbed.BranchTrace.Contact.donor_cone
#print axioms SplaySplit.Perturbed.BranchTrace.Contact.same_outer_side
