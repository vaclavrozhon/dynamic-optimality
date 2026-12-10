import SplayTraversal.DateRowBill

/-! The exact unmatched top frame of an odd bottom-up search. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Counting Gap.BlockWords

def frameBits (fs : List (Frame Nat)) := fs.map (fun f=>decide (f.dir=.R))

theorem frame_partition (fs : List (Frame Nat)) :
    fs.length = 2*(losses fs).length+2*fees (frameBits fs)+fs.length%2 := by
  induction fs using List.twoStepInduction with
  | nil => decide
  | singleton a => simp [losses,frameBits,fees]
  | cons_cons a b fs ih =>
    rcases a with ⟨d,k,l⟩;rcases b with ⟨e,q,r⟩
    cases d <;> cases e <;> simp [losses,frameBits,fees] at * <;> omega

theorem odd_disjoint (xs : List Bool) (odd : xs.length%2=1) :
    Pick xs.tail (fees xs.reverse) := by
  cases xs with
  | nil => simp at odd
  | cons a xs =>
    have even : xs.reverse.length%2=0 := by simp at odd ⊢;omega
    rw [List.reverse_cons,fees_append_single _ _ even]
    simpa using (actual xs.reverse).rev

theorem frame_date_partition {h : Height} {T : BinaryTree Nat} {x : Nat}
    : let xs:=cells h T x
    (descend T x).2.length =
    2*(losses (descend T x).2).length + 2*fees (xs.map Prod.snd).reverse + xs.length%2 := by
  dsimp only
  simpa [cells,frameBits,List.map_map,Function.comp_def] using frame_partition (descend T x).2

end SplayTraversal.Physical.Date
