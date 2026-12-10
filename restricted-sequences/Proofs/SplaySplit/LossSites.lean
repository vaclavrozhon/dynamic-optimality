import SplaySplit.ContactLog

/-! Explicit finite losing-contact receipts. Their donor is the unique
previous contact, and a target has at most one gap crossing a fixed date.
These identities hold for arbitrary physical row logs. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ContactLog
variable {n : Nat} {rows : Fin n → Row}

theorem Contact.same_donor {a v w : Fin n} {y : Nat}
    (c : Contact rows a v y) (d : Contact rows a w y) : v = w := by
  rcases lt_trichotomy v w with earlier | same | later
  · exact (d.missed v c.lt earlier c.second).elim
  · exact same
  · exact (c.missed w d.lt later d.second).elim

theorem Contact.same_receiver {a b v : Fin n} {y : Nat}
    (c : Contact rows a v y) (d : Contact rows b v y) : a = b := by
  rcases lt_trichotomy a b with earlier | same | later
  · exact (c.missed b earlier d.lt d.first).elim
  · exact same
  · exact (d.missed a later c.lt c.first).elim

theorem Contact.crossing_unique {a v b w : Fin n} {y cut : Nat}
    (c : Contact rows a v y) (d : Contact rows b w y)
    (ac : a.val < cut) (cv : cut ≤ v.val) (bc : b.val < cut) (cw : cut ≤ w.val) :
    a = b ∧ v = w := by
  have same : a = b := by
    rcases lt_trichotomy a b with earlier | same | later
    · exact (c.missed b earlier (show b < v from by change b.val < v.val; omega) d.first).elim
    · exact same
    · exact (d.missed a later (show a < w from by change a.val < w.val; omega) c.first).elim
  refine ⟨same, ?_⟩
  subst b
  exact c.same_donor d

end ContactLog

abbrev LossSite {n : Nat} (rows : Fin n → Row) := ↥(ContactLog.sites rows)

namespace LossSite
variable {n : Nat} {rows : Fin n → Row}

def receiver (s : LossSite rows) : Fin n := s.val.1
def target (s : LossSite rows) : Nat := s.val.2

theorem certificate (s : LossSite rows) :
    ∃ a : Fin n, ContactLog.Contact rows a s.receiver s.target ∧
      s.target ∈ Date.losses (descend (rows a).tree (rows a).source).2 := by
  have within := (mem_sigma.1 s.property).2
  exact (mem_filter.1 within).2

def donor (s : LossSite rows) : Fin n := (certificate s).choose

theorem contact (s : LossSite rows) : ContactLog.Contact rows s.donor s.receiver s.target :=
  (certificate s).choose_spec.1

theorem lost (s : LossSite rows) :
    s.target ∈ Date.losses (descend (rows s.donor).tree (rows s.donor).source).2 :=
  (certificate s).choose_spec.2

theorem eq_of_receiver_target {s t : LossSite rows}
    (receiver : s.receiver = t.receiver) (target : s.target = t.target) : s = t := by
  apply Subtype.ext
  exact Sigma.ext receiver (heq_of_eq target)

theorem eq_of_donor_target {s t : LossSite rows}
    (donor : s.donor = t.donor) (target : s.target = t.target) : s = t := by
  apply eq_of_receiver_target ?_ target
  have second : ContactLog.Contact rows s.donor t.receiver s.target := by
    simpa only [donor, target] using t.contact
  exact s.contact.same_donor second

theorem eq_at_cut {s t : LossSite rows} {cut : Nat} (target : s.target = t.target)
    (sd : s.donor.val < cut) (sr : cut ≤ s.receiver.val)
    (td : t.donor.val < cut) (tr : cut ≤ t.receiver.val) : s = t := by
  have second : ContactLog.Contact rows t.donor t.receiver s.target := by
    simpa only [target] using t.contact
  have same := s.contact.crossing_unique second sd sr td tr
  exact eq_of_receiver_target same.2 target

end LossSite
end
end SplaySplit
#print axioms SplaySplit.ContactLog.Contact.crossing_unique
#print axioms SplaySplit.LossSite.eq_at_cut
