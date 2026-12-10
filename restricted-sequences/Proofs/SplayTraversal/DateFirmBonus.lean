import SplayTraversal.DateMixedWinner
import SplayTraversal.DateFirmArrival

namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def mixedBonus : List (Frame Nat) → Nat
  | f::g::_ => if f.dir=g.dir then 0 else 1
  | _ => 0

theorem firm_row_bonus {h : Height} {T : BinaryTree Nat} {x : Nat} {v : Int}
    (bst : T.IsBST) (has : x∈T) (fresh : Cold h v T) (ok : Valid h T) :
    (losses (descend T x).2).length+mixedBonus (descend T x).2+(firmKeys h T).card ≤
      ((visited T x).map h).toFinset.card + (firmKeys (paint h v T x) (splay T x)).card := by
  have base:=arrivals_budget bst has fresh ok ∅ (by simp)
  cases tape : (descend T x).2 with
  | nil =>simpa [tape,mixedBonus] using base
  | cons f fs =>
    cases fs with
    | nil=>simpa [tape,mixedBonus] using base
    | cons g fs =>
      by_cases eq:f.dir=g.dir
      · simpa [tape,mixedBonus,eq] using base
      · obtain ⟨firm,seen,unlost⟩:=mixed_deepest_bonus bst has fresh ok tape eq
        have extra:=arrivals_budget bst has fresh ok {f.key} (by
          intro y ym
          have ey:=mem_singleton.1 ym
          exact ey ▸ ⟨seen,firm,unlost⟩)
        simpa [tape,mixedBonus,eq] using extra

end
end SplayTraversal.Physical.Date
#print axioms SplayTraversal.Physical.Date.firm_row_bonus
