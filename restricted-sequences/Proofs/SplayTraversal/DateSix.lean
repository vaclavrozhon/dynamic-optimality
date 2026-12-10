import SplayTraversal.DateTotal
import SplayTraversal.DatePairBill

/-! Sharper whole-word ledger: six times the actual mandatory records
covers the rotation count. Node visits add exactly one per query. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary SplayPath
noncomputable section
attribute [local instance] Classical.propDecidable

theorem rotation_ledger {T : BinaryTree Nat} {h : Height} {t : Nat}
    (w : List Nat) (bst : T.IsBST) (ok : Valid h T) (fresh : Cold h (t:Int) T)
    (has : ∀x∈w,x∈T) : RotationCost T w+2*(firmKeys h T).card ≤
      6*recordsFrom t T h w+2*(firmKeys (runFrom t T h w).2 (runFrom t T h w).1).card := by
  induction w generalizing T h t with
  | nil => simp [recordsFrom,RotationCost,runFrom]
  | cons x xs ih =>
    have key:=has x (.head _)
    have row:=rotation_row_bill bst ok key
    have firm:=firm_row bst key fresh ok
    have stock:=ih (IsBST_splay T x bst) (row_valid bst key fresh ok)
      (next_fresh x fresh) (fun y m=>next_member.2 (has y (.tail _ m)))
    have castDate : Int.ofNat t=(t:Int):=rfl
    simp only [recordsFrom,RotationCost,runFrom,castDate]
    omega

theorem one_mark_per_query {T : BinaryTree Nat} {h : Height} {t : Nat}
    (w : List Nat) (has : ∀x∈w,x∈T) : w.length≤recordsFrom t T h w := by
  induction w generalizing T h t with
  | nil => rfl
  | cons x xs ih =>
    have key:=has x (.head _)
    have marked : x∈marks h T x:=Finset.mem_filter.2
      ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 key),key,fun z _ ne lo hi=>by simp at lo hi;omega⟩
    have positive : 0<(marks h T x).card:=Finset.card_pos.2 ⟨x,marked⟩
    have tail:=ih (T:=splay T x) (h:=paint h (t:Int) T x) (t:=t+1) (fun y m=>next_member.2 (has y (.tail _ m)))
    simp only [List.length_cons,recordsFrom];omega

theorem strict_record_rotation (T : BinaryTree Nat) (w : List Nat)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) : RotationCost T w ≤ 6 * records T w := by
  have ledger:=rotation_ledger w bst (initial_valid bst) (initial_fresh T) successful
  have start:=firms_initial_size T (initial_firm bst)
  have finish:=firms_le_size (history T w).2 (history T w).1
  have keys: (history T w).1.toKeyList=T.toKeyList := run_keys ..
  rw [keys] at finish
  change _ ≤ 6*records T w+2*(firmKeys (history T w).2 (history T w).1).card at ledger
  omega

theorem strict_record_visits_seven (T : BinaryTree Nat) (w : List Nat)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    records T w ≤ VisitCost T w ∧ VisitCost T w ≤ 6*records T w+w.length ∧
      6*records T w+w.length ≤ 7*records T w := by
  have lower:=(strict_record_visits T w bst successful).1
  have upper:=strict_record_rotation T w bst successful
  have each : w.length ≤ records T w := one_mark_per_query w successful
  rw [visit_eq] at lower ⊢
  omega

theorem strict_record_sequence_cost_six (T : BinaryTree Nat) (w : List Nat)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    splay.sequence_cost T w.get ≤ 6*(records T w : ℝ) := by
  rw [←rotation_cost_eq_sequence T w bst successful]
  exact_mod_cast strict_record_rotation T w bst successful

end
#print axioms strict_record_visits_seven
#print axioms strict_record_sequence_cost_six
end SplayTraversal.Physical.Date
