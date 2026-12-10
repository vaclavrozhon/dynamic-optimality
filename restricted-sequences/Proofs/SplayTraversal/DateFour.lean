import SplayTraversal.DateHotMatching
import SplayTraversal.DateFirmBonus
import SplayTraversal.DateRayCells
import SplayTraversal.DateTerminal
import SplayTraversal.DateSix
import SplayTraversal.DateOrdered

/-! The signed-date marks pay each source plateau and each genuine
comparison side of every hotter plateau. Newly firm innermost winners
pay the exceptional double at the source. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Counting Gap.BlockWords SplayPath
noncomputable section

private theorem mixed_from_bits (fs : List (Frame Nat)) :
    fees ((frameBits fs).take 2)=mixedBonus fs := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    cases fs with
    | nil => rfl
    | cons g fs =>
      cases f with | mk dirf k a =>
        cases g with | mk dirg j b =>
          cases dirf <;> cases dirg <;> rfl

theorem rotation_four_row {h : Height} {T : BinaryTree Nat} {x : Nat} {v : Int}
    (bst : T.IsBST) (key : x∈T) (fresh : Cold h v T) (ok : Valid h T) :
    (descend T x).2.length+2*(firmKeys h T).card ≤ 4*(marks h T x).card+
      2*(firmKeys (paint h v T x) (splay T x)).card := by
  let xs:=cells h T x
  have heap:=valid_heap ok
  have shape:terminal_shape xs (h x):=terminal_word bst key ok
  have comb:=hot_matching xs (h x) (walk_dates (native_walk h T x) heap)
    (cell_above_source bst heap key) (native_plateaus ok x) shape
  have phys:=firm_row_bonus bst key fresh ok
  have fee:=frame_date_partition (h:=h) (T:=T) (x:=x)
  have signed:=marks_card_eq_signedDates bst heap key
  have dates: insert (h x) (dateSet xs)=((visited T x).map h).toFinset:=cell_dates_with_source h bst key
  have real: hotSites xs (h x)=signedDates h T x:=cells_hot_set h bst key
  have bits:(xs.map Prod.snd).reverse=frameBits (descend T x).2:=by
    simp [xs,cells,frameBits,List.map_map,Function.comp_def]
  have bonus : deepBonus xs=mixedBonus (descend T x).2:=by
    simp only [deepBonus,deepFee,bits,mixed_from_bits]
  change (descend T x).2.length=2*(losses (descend T x).2).length+
    2*fees (xs.map Prod.snd).reverse+xs.length%2 at fee
  rw [dates,real,bonus] at comb
  omega

theorem rotation_four_ledger {T : BinaryTree Nat} {h : Height} {t : Nat}
    (w : List Nat) (bst : T.IsBST) (valid : Valid h T) (fresh : Cold h (t:Int) T)
    (has : ∀x∈w,x∈T) : RotationCost T w+2*(firmKeys h T).card ≤
      4*recordsFrom t T h w+2*(firmKeys (runFrom t T h w).2 (runFrom t T h w).1).card := by
  induction w generalizing T h t with
  | nil => simp [recordsFrom,RotationCost,runFrom]
  | cons x xs ih =>
    have key:=has x (.head _)
    have row:=rotation_four_row bst key fresh valid
    have stock:=ih (IsBST_splay T x bst) (row_valid bst key fresh valid)
      (next_fresh x fresh) (fun y m=>next_member.2 (has y (.tail _ m)))
    have castDate : Int.ofNat t=(t:Int):=rfl
    simp only [recordsFrom,RotationCost,runFrom,castDate]
    omega

theorem strict_record_rotation_four (T : BinaryTree Nat) (w : List Nat)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) : RotationCost T w ≤ 4 * records T w := by
  have ledger:=rotation_four_ledger w bst (initial_valid bst) (initial_fresh T) successful
  have start:=firms_initial_size T (initial_firm bst)
  have finish:=firms_le_size (history T w).2 (history T w).1
  have keys:(history T w).1.toKeyList=T.toKeyList:=run_keys ..
  rw [keys] at finish
  change _ ≤ 4*records T w+2*(firmKeys (history T w).2 (history T w).1).card at ledger
  omega

theorem ordered_strict_record_visits_five {α : Type} [LinearOrder α] (T : BinaryTree α) (w : List α)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    orderedRecords T w ≤ VisitCost T w ∧ VisitCost T w ≤ 4*orderedRecords T w+w.length ∧
      4*orderedRecords T w+w.length ≤ 5*orderedRecords T w := by
  obtain ⟨b,m,e⟩:=rank_transport T w bst successful
  let f:=SplaySearch.Rank.rank T.toKeyList
  have low:=(ordered_strict_record_visits T w bst successful).1
  have rr:=strict_record_rotation_four (T.map f) (w.map f) b m
  have each:w.length≤orderedRecords T w:=by
    simpa [f,orderedRecords,records] using (one_mark_per_query (h:=initial (T.map f)) (t:=1) (w.map f) m)
  rw [visit_eq,visit_eq,List.length_map] at e
  change RotationCost (T.map f) (w.map f)≤4*orderedRecords T w at rr
  change RotationCost (T.map f) (w.map f)+w.length=RotationCost T w+w.length at e
  rw [visit_eq] at low ⊢
  omega

theorem ordered_strict_record_cost_four {α : Type} [LinearOrder α] (T : BinaryTree α) (w : List α)
    (bst : T.IsBST) (successful : ∀x∈w,x∈T) :
    splay.sequence_cost T w.get ≤ 4*(orderedRecords T w : ℝ) := by
  rw [←rotation_cost_eq_sequence T w bst successful]
  have tot:=(ordered_strict_record_visits_five T w bst successful).2.1
  rw [visit_eq] at tot
  exact_mod_cast Nat.le_of_add_le_add_right tot

end
#print axioms rotation_four_row
#print axioms ordered_strict_record_cost_four
#print axioms ordered_strict_record_visits_five
end SplayTraversal.Physical.Date
