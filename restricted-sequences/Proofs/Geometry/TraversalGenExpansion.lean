import Geometry.TraversalGenRun
import Geometry.TraversalAtomCut
import Geometry.RunSum

/-! Summing the true underthreshold expansion over singleton forks and
fork-free intervals, allowing any starting signed heights. -/
namespace DequeSplit

private theorem gen_rows_distinct (T : Tree) (Z : Ceilings) (xs : List Int) (base : Nat) :
    ∀r∈T.genRows Z xs base,r.Nodup := by
  induction T generalizing xs base with
  | nil => simp [Tree.genRows]
  | node l s d r ih jh =>
    intro row m
    simp only [Tree.genRows,List.mem_cons,List.mem_append] at m
    rcases m with e | e | e
    · subst row; exact marks_distinct ..
    · exact ih _ _ _ e
    · exact jh _ _ _ e

theorem gen_partition_expansion (T : Tree) (Z : Ceilings) (xs : List Int) (dim : xs.length=T.size)
    (ord : T.ordered) (fresh : T.Fresh xs) :
    let gs := BranchSpans.spans (T.branchRanks 0) 0 T.size
    T.genCost Z xs 0≤(Tree.runCoefficient+1)*(T.size+T.genGroupCost Z xs 0 gs) := by
  let gs := BranchSpans.spans (T.branchRanks 0) 0 T.size
  have each (g : Span) (m : g∈gs) : T.genRunFee Z xs 0 g≤
      (Tree.runCoefficient+1)*((g.hi-g.lo)+T.genRunRows Z xs 0 g) := by
    have bounds := BranchSpans.span_bounds m
    rcases BranchSpans.span_homogeneous m with ⟨single,flag⟩ | empty
    · have small := sum_rows (T.genRows Z xs 0) (rowFee g) (rowHit g) (fun r hr=>singleton_row single r (gen_rows_distinct T Z xs 0 r hr))
      change T.genRunFee Z xs 0 g ≤ T.genRunRows Z xs 0 g at small
      have grow := Nat.mul_le_mul_right ((g.hi-g.lo)+T.genRunRows Z xs 0 g) (show 1≤Tree.runCoefficient+1 by omega)
      rw [Nat.one_mul] at grow;omega
    · have fee := T.gen_run_expansion Z xs 0 g dim ord fresh (Nat.zero_le _) bounds.2.2 (fun k mk hk=>empty k hk mk)
      exact Nat.le_trans fee (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have fee := sum_rows gs _ _ each
  rw [scale_sum,add_sums] at fee
  have widths := BranchSpans.widths_sum (T.branchRanks 0) 0 T.size
  change (gs.map (fun g=>g.hi-g.lo)).sum=T.size at widths
  rw [widths] at fee
  have sumRows := transpose (T.genRows Z xs 0) gs (fun r g=>rowHit g r)
  change T.genGroupCost Z xs 0 gs=(gs.map (T.genRunRows Z xs 0)).sum at sumRows
  rw [←sumRows] at fee
  have cover := sum_rows (T.genRows Z xs 0) List.length (fun r=>(gs.map (fun g=>rowFee g r)).sum) (by
    intro r m
    apply row_covered
    intro k mk
    have ok := GenProjection.rows_ranks Z T xs 0 dim r m k mk
    exact BranchSpans.covers _ _ _ _ ok.1 ok.2)
  change T.genCost Z xs 0≤_ at cover
  rw [transpose] at cover
  exact Nat.le_trans cover fee


#print axioms gen_partition_expansion
end DequeSplit
