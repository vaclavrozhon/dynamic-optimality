import Geometry.RunProjection
import Geometry.BranchSpans

/-! Summing the expanded literal rank-span charges. A binary pivot occupies
one singleton, and a true row contains each of its physical ranks at most once. -/
namespace DequeSplit
open DequeHeights

theorem marks_distinct (s : Int) (b : Nat) (xs : List Int) : (marks s b xs).Nodup := by
  induction xs generalizing b with
  | nil => simp [marks]
  | cons x xs ih =>
    by_cases e:x=s
    · have no : b∉marks s (b+1) xs := by intro m;have := (marks_range s _ xs b m).1;omega
      simp [marks,e,no,ih]
    · simp [marks,e,ih]

private theorem rows_distinct (T : Tree) (xs : List Int) (base : Nat) : ∀r∈T.rows xs base,r.Nodup := by
  induction T generalizing xs base with
  | nil => simp [Tree.rows]
  | node l s d r ih jh =>
    intro row m
    simp only [Tree.rows,List.mem_cons,List.mem_append] at m
    rcases m with h | h | h
    · subst row; exact marks_distinct ..
    · exact ih _ _ _ h
    · exact jh _ _ _ h

theorem singleton_row {g : Span} (width : g.hi=g.lo+1) (r : List Nat) (nd : r.Nodup) :
    rowFee g r≤rowHit g r := by
  have number : rowFee g r≤1 := by
    have sub : r.filter (fun k=>decide (g.holds k))⊆[g.lo] := by
      intro k h
      have lo := (of_decide_eq_true (List.mem_filter.mp h).2 : g.holds k)
      obtain ⟨a,b⟩ := lo
      simp only [List.mem_singleton];omega
    have unique : (r.filter (fun k=>decide (g.holds k))).Nodup := List.filter_sublist.nodup nd
    simpa [rowFee] using unique.length_le_of_subset sub
  unfold rowHit; split <;> omega

theorem sum_rows {α : Type} (rs : List α) (f g : α→Nat) (le : ∀r∈rs,f r≤g r) :
    (rs.map f).sum≤(rs.map g).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have h := le r List.mem_cons_self
    have k := ih (fun t m=>le t (List.mem_cons_of_mem _ m))
    simp;omega

theorem add_sums {α : Type} (rs : List α) (f g : α→Nat) :
    (rs.map (fun x=>f x+g x)).sum=(rs.map f).sum+(rs.map g).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [ih];omega

theorem scale_sum {α : Type} (rs : List α) (c : Nat) (f : α→Nat) :
    (rs.map (fun i=>c*f i)).sum=c*(rs.map f).sum := by
  induction rs with
  | nil => simp
  | cons i rs ih => simp [ih,Nat.mul_add]

theorem transpose {α β : Type} (rs : List α) (gs : List β) (f : α→β→Nat) :
    (rs.map (fun r=>(gs.map (f r)).sum)).sum=(gs.map (fun g=>(rs.map (fun r=>f r g)).sum)).sum := by
  induction rs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction gs with
    | nil => rfl
    | cons g gs ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih
  | cons x rs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (add_sums gs (f x) _).symm

theorem row_covered (r : List Nat) (gs : List Span) (cover : ∀k∈r,∃g∈gs,g.holds k) :
    r.length≤(gs.map (fun g=>rowFee g r)).sum := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons k r ih =>
    obtain ⟨a,m,hit⟩ := cover k List.mem_cons_self
    have positive : 0<(gs.map (fun g=>rowFee g [k])).sum := by
      have one : rowFee a [k]=1 := by simp [rowFee,hit]
      have yes : 1∈gs.map (fun g=>rowFee g [k]) := List.mem_map.mpr ⟨a,m,one⟩
      generalize v : gs.map (fun g=>rowFee g [k]) = ys at *
      clear v
      induction ys with
      | nil => simp at yes
      | cons y ys ih =>
        simp only [List.mem_cons] at yes
        rw [List.sum_cons]
        rcases yes with e | e
        · omega
        · have := ih e;omega
    have rest := ih (fun k h=>cover k (List.mem_cons_of_mem _ h))
    have split : ∀g,rowFee g (k::r)=rowFee g [k]+rowFee g r := fun g=>rowFee_append g [k] r
    rw [List.map_congr_left (fun g _=>split g),add_sums];simp;omega

theorem partition_expansion (T : Tree) (xs : List Int) (dim : xs.length=T.size)
    (ord : T.ordered) (fresh : T.Fresh xs) :
    let gs := BranchSpans.spans (T.branchRanks 0) 0 T.size
    T.cost xs≤(Tree.runCoefficient+1)*(T.size+T.groupCost xs 0 gs) := by
  let gs := BranchSpans.spans (T.branchRanks 0) 0 T.size
  have each (g : Span) (m : g∈gs) : T.runFee xs 0 g≤
      (Tree.runCoefficient+1)*((g.hi-g.lo)+T.runRows xs 0 g) := by
    have bounds := BranchSpans.span_bounds m
    rcases BranchSpans.span_homogeneous m with ⟨single,flag⟩ | empty
    · have small := sum_rows (T.rows xs 0) (rowFee g) (rowHit g) (fun r hr=>singleton_row single r (rows_distinct T xs 0 r hr))
      change T.runFee xs 0 g ≤ T.runRows xs 0 g at small
      have grow := Nat.mul_le_mul_right ((g.hi-g.lo)+T.runRows xs 0 g) (show 1≤Tree.runCoefficient+1 by omega)
      rw [Nat.one_mul] at grow;omega
    · have fee := T.run_expansion xs 0 g dim ord fresh (Nat.zero_le _) bounds.2.2 (fun k mk hk=>empty k hk mk)
      exact Nat.le_trans fee (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have fee := sum_rows gs _ _ each
  rw [scale_sum,add_sums] at fee
  have widths := BranchSpans.widths_sum (T.branchRanks 0) 0 T.size
  change (gs.map (fun g=>g.hi-g.lo)).sum=T.size at widths
  rw [widths] at fee
  have sumRows := transpose (T.rows xs 0) gs (fun r g=>rowHit g r)
  change T.groupCost xs 0 gs=(gs.map (T.runRows xs 0)).sum at sumRows
  rw [←sumRows] at fee
  have cover := sum_rows (T.rows xs 0) List.length (fun r=>(gs.map (fun g=>rowFee g r)).sum) (by
    intro r m
    apply row_covered
    intro k mk
    have ok := Project.rows_ranks T xs 0 dim r m k mk
    exact BranchSpans.covers _ _ _ _ ok.1 ok.2)
  rw [rows_volume,transpose] at cover
  exact Nat.le_trans cover fee

end DequeSplit
