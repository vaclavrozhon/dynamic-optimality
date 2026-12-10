import SplayTraversal.DateWalk
import SplayTraversal.DateFirm

/-! The ordinary successful path costs two steps per double and at most
two more for the source and a final single. The saved boundary in each
nonempty dated matching pays these last two steps. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary Counting Gap.BlockWords

private def rightBits (fs : List (Frame Nat)) := fs.map (fun f=>decide (f.dir=.R))

private theorem frame_budget (fs : List (Frame Nat)) :
    fs.length ≤ 2*(losses fs).length+2*fees (rightBits fs)+1 := by
  induction fs using List.twoStepInduction with
  | nil => decide
  | singleton a => simp [losses,rightBits,fees]
  | cons_cons a b fs ih =>
    rcases a with ⟨d,k,l⟩
    rcases b with ⟨e,q,r⟩
    cases d <;> cases e <;> simp [losses,rightBits,fees] at * <;> omega

theorem native_row_bill {T : BinaryTree Nat} {h : Height} {x : Nat}
    (bst : T.IsBST) (ok : Valid h T) (has : x∈T) :
    (visited T x).length ≤ 2*(losses (descend T x).2).length+6*(marks h T x).card := by
  let fs:=(descend T x).2
  let xs:=cells h T x
  have native := visited_native bst has
  have sized:(visited T x).length=fs.length+1:=by simp [native,fs]
  have datele:=distinct_dates_le_marks bst (valid_heap ok) has
  have sound : dateSet xs ⊆ ((visited T x).map h).toFinset:=by
    intro v vm
    rw [native]
    simpa [xs,cells,dateSet,List.map_map,Function.comp_def] using
      (Or.inr (a:=v=h x) (by simpa [xs,cells,dateSet,List.map_map,Function.comp_def] using vm) :
        v=h x ∨ v∈((descend T x).2.map (fun f=>h f.key)))
  have card: (dateSet xs).card≤(marks h T x).card:=(Finset.card_le_card sound).trans datele
  have bitseq : (xs.map Prod.snd).reverse=rightBits fs:=by
    simp [xs,fs,cells,rightBits,List.map_map,Function.comp_def]
  rw [sized]
  by_cases empty : xs=[]
  · have no:fs=[]:=by
      have z:=congrArg List.length empty
      simp [xs,cells] at z
      exact z
    have seen:(visited T x)=[x]:=by simpa [fs] using (show (visited T x)=_ from native.trans
      (by change (fs.map Frame.key).reverse++[x]=[x];rw[no];rfl))
    have positive:1≤(marks h T x).card:=by simpa [seen] using datele
    change fs.length+1≤2*(losses fs).length+6*(marks h T x).card
    simp [no,losses];omega
  · have mix:=actual_mixed_nonempty xs empty (walk_dates (native_walk h T x) (valid_heap ok))
       (native_plateaus ok x)
    rw [bitseq] at mix
    have pay:=frame_budget fs
    change fs.length+1≤2*(losses fs).length+6*(marks h T x).card
    omega

#print axioms native_row_bill
end SplayTraversal.Physical.Date
