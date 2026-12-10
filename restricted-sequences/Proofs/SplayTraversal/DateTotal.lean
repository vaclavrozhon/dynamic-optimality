import SplayTraversal.DateHistory
import SplayTraversal.DateRowBill
import Splay.PublicPathCost

/-! Ordinary bottom-up Splay on arbitrary successful words: strict records
of the actual pre-access dates approximate its genuine search cost. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary SplayPath
noncomputable section

/-- The strict records of the actual pre-access dates, measured before each
ordinary splay stamps all and only the path vertices. -/
def recordsFrom (t : Nat) (T : BinaryTree Nat) (h : Height) : List Nat → Nat
  | [] => 0
  | x::xs => (marks h T x).card + recordsFrom (t+1) (splay T x) (paint h (t:Int) T x) xs

def records (T : BinaryTree Nat) (w : List Nat) := recordsFrom 1 T (initial T) w

private theorem row_lower {T : BinaryTree Nat} {h : Height} {x : Nat}
    (bst : T.IsBST) (ok : Valid h T) (has : x∈T) : (marks h T x).card≤(visited T x).length := by
  classical
  have sub : marks h T x ⊆ (visited T x).toFinset := fun _ key=>
    List.mem_toFinset.2 (strict_seen bst (valid_heap ok) has (Finset.mem_filter.1 key).2)
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

private theorem total_ledger {T : BinaryTree Nat} {h : Height} {t : Nat}
    (w : List Nat) (bst : T.IsBST) (ok : Valid h T) (fresh : Cold h (t:Int) T)
    (has : ∀x∈w,x∈T) :
    recordsFrom t T h w ≤ VisitCost T w ∧
      VisitCost T w+2*(firmKeys h T).card ≤
        8*recordsFrom t T h w + 2*(firmKeys (runFrom t T h w).2 (runFrom t T h w).1).card := by
  induction w generalizing T h t with
  | nil => simp [recordsFrom,VisitCost,runFrom]
  | cons x xs ih =>
    have key:=has x (.head _)
    have frame : (visited T x).length=(descend T x).2.length+1 := by
      simp [visited_native bst key]
    have lo:=row_lower bst ok key
    have hi:=native_row_bill bst ok key
    have firm:=firm_row bst key fresh ok
    obtain ⟨prev,stock⟩:=ih (IsBST_splay T x bst) (row_valid bst key fresh ok)
      (next_fresh x fresh) (fun y m=>next_member.2 (has y (.tail _ m)))
    have castDate : Int.ofNat t = (t:Int) := rfl
    simp only [recordsFrom,VisitCost,runFrom,castDate]
    constructor <;> omega

/-- No completeness assumption and no cost proportional to the dictionary:
the word may repeat, omit, or never touch arbitrary initial keys. -/
theorem strict_record_visits (T : BinaryTree Nat) (w : List Nat)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    records T w ≤ VisitCost T w ∧ VisitCost T w ≤ 8 * records T w := by
  obtain ⟨lo,hi⟩:=total_ledger w bst (initial_valid bst) (initial_fresh T) successful
  have start:=firms_initial_size T (initial_firm bst)
  have finish:=firms_le_size (history T w).2 (history T w).1
  have keys: (history T w).1.toKeyList=T.toKeyList := run_keys .. 
  rw [keys] at finish
  change _ ≤ 8*records T w+2*(firmKeys (history T w).2 (history T w).1).card at hi
  exact ⟨lo,by omega⟩

/-- The same result in the pinned library's sequence-cost convention. -/
theorem strict_record_sequence_cost (T : BinaryTree Nat) (w : List Nat)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    (records T w : ℝ) ≤ splay.sequence_cost T w.get+w.length ∧
      splay.sequence_cost T w.get+w.length ≤ 8*(records T w : ℝ) := by
  rw [←rotation_cost_eq_sequence T w bst successful]
  have bounds:=strict_record_visits T w bst successful
  rw [visit_eq] at bounds
  exact_mod_cast bounds

end
#print axioms strict_record_visits
#print axioms strict_record_sequence_cost
end SplayTraversal.Physical.Date
