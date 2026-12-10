import SplayTraversal.DateTurns
import SplayTraversal.DateParity

/-! The unmatched shallowest frame of an odd row saves one unit at its
first plateau. The exact bottom-up count now gives a bound on rotations
without a separate per-query surcharge. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Counting Gap.BlockWords

theorem mixed_parity (xs : List Cell) (desc : xs.Pairwise (fun a b=>b.1≤a.1))
    (shape : EveryPlateau xs) :
    2*fees (xs.map Prod.snd).reverse+xs.length%2 ≤ 4*(dateSet xs).card := by
  by_cases even : xs.length%2=0
  · have p : Pick (xs.map Prod.snd) (fees (xs.map Prod.snd).reverse):=by
      simpa using (actual (xs.map Prod.snd).reverse).rev
    have bound:=two_per_date xs desc shape p
    omega
  · have odd:xs.length%2=1:=by omega
    have p:=odd_disjoint (xs.map Prod.snd) (by simpa using odd)
    cases xs with
    | nil => simp at odd
    | cons a xs =>
      have bound:=spent_first a xs desc shape p
      omega

theorem rotation_row_bill {T : BinaryTree Nat} {h : Height} {x : Nat}
    (bst : T.IsBST) (ok : Valid h T) (has : x∈T) :
    (descend T x).2.length ≤ 2*(losses (descend T x).2).length+4*(marks h T x).card := by
  let xs:=cells h T x
  have sound : dateSet xs ⊆ ((visited T x).map h).toFinset:=by
    intro v vm
    rw [visited_native bst has]
    simpa [xs,cells,dateSet,List.map_map,Function.comp_def] using
      (Or.inr (a:=v=h x) (by simpa [xs,cells,dateSet,List.map_map,Function.comp_def] using vm) :
        v=h x ∨ v∈((descend T x).2.map (fun f=>h f.key)))
  have bill: (dateSet xs).card≤(marks h T x).card:=
    (Finset.card_le_card sound).trans (distinct_dates_le_marks bst (valid_heap ok) has)
  have parts:=frame_date_partition (h:=h) (T:=T) (x:=x)
  have directions:=mixed_parity xs (walk_dates (native_walk h T x) (valid_heap ok)) (native_plateaus ok x)
  change (descend T x).2.length=2*(losses (descend T x).2).length+2*fees (xs.map Prod.snd).reverse+xs.length%2 at parts
  omega

theorem actual_plateau_turns {T : BinaryTree Nat} {h : Height} (x : Nat) (ok : Valid h T)
    (pre mid post : List Cell) (v : Int) (cut : cells h T x=pre++mid++post)
    (constant : ∀c∈mid,c.1=v) : Counting.turns (mid.map Prod.snd)≤3 :=
  (native_plateaus ok x pre mid post v cut constant).turns_le

#print axioms rotation_row_bill
#print axioms actual_plateau_turns
end SplayTraversal.Physical.Date
