import SplayTraversal.ComponentMixed
import SplayTraversal.FringeMates

/-! Finite invoices for actual in-component endpoints whose physical
bottom-up mate lies beyond a previous-query wall. -/
namespace SplayTraversal.Physical.Gap
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Fringe Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def crossingNames (mark : Nat→Bool) : List (Frame Nat)→List Nat
  | a::b::fs =>
    if mark a.key=mark b.key then crossingNames mark fs
    else (if mark a.key then a.key else b.key)::crossingNames mark fs
  | _=>[]

theorem names_count (mark : Nat→Bool) (fs : List (Frame Nat)) :
    (crossingNames mark fs).length=separated mark fs := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b fs ih => by_cases same : mark a.key=mark b.key <;>
      simp [crossingNames,separated,same,ih,Nat.add_comm]

theorem crossing_receipt {fs : List (Frame Nat)} {y q : Nat} (h : Mates fs y q)
    (mark : Nat→Bool) (hy : mark y=true) (hq : mark q=false) :
    y∈crossingNames mark fs := by
  induction h with
  | this f g fs => simp [crossingNames,hy,hq]
  | flip f g fs => simp [crossingNames,hy,hq]
  | later f g old ih =>
    by_cases same : mark f.key=mark g.key <;> simp [crossingNames,same,ih hy hq]

def receiverSet {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) : Finset Nat :=
  (crossingNames (fun y=>decide (InComponent w i y)) (descend (splaySeq T w i.castSucc) (w i)).2).toFinset

theorem receipt_for {m : Nat} {T : BinaryTree Nat} {w : Fin m→Nat} {i : Fin m} {y q : Nat}
    (mat : Mates (descend (splaySeq T w i.castSucc) (w i)).2 y q)
    (inside : InComponent w i y) (outside : ¬InComponent w i q) : y∈receiverSet T w i :=
  List.mem_toFinset.2 (crossing_receipt mat _ (decide_eq_true inside) (decide_eq_false outside))

theorem total_receipts {m : Nat} {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w) :
    ∑i,(receiverSet T w i).card ≤ 12*m := by
  apply le_trans _ (all_mixed_le_twelve w bst has av distinct)
  exact sum_le_sum (fun i _=>(List.toFinset_card_le _).trans_eq (names_count ..))

#print axioms total_receipts
#print axioms receipt_for
end
end SplayTraversal.Physical.Gap
