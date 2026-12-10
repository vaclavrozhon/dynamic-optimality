import Geometry.TraversalForkLog

/-! An arbitrary ancestor-closed set of retained genuine split rows.
The flags of the two-level incidence proof can be chosen *after* the
execution, as the distinct ranks on these rows. Each such rank then
lies in its own singleton part. The bottom incidence terms cancel. -/
namespace DequeSplit.Fringe.Cut
open DequeSplit DequeHeights ForkRecurrence

def keptRows : Cut → Ceilings → List Int → Nat → List (List Nat)
  | .empty,_,_,_ | .port _ _ _ _,_,_,_ => []
  | .node l s _ r,C,xs,b =>
    let p := b+l.fine.size
    let x := (xs.drop l.fine.size).headD 0
    let ls := scanBack s (min (C.left p) x) (xs.take l.fine.size)
    let rs := scanFrom s (min (C.right p) x) (xs.drop (l.fine.size+1))
    marks s b (ls++s::rs)::(l.keptRows C ls b++r.keptRows C rs (p+1))

def retainedVolume (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) :=
  ((F.keptRows C xs b).map List.length).sum

def support (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) :=
  (F.keptRows C xs b).flatten.eraseDups

theorem actual_rows (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) :
    F.keptRows C xs b ⊆ F.fine.genRows C xs b := by
  induction F generalizing xs b with
  | empty | port => simp [keptRows]
  | node l s d r ih jh =>
    intro row mem
    simp only [keptRows,List.mem_cons,List.mem_append] at mem
    simp only [fine,Tree.genRows,List.mem_cons,List.mem_append]
    rcases mem with eq|ml|mr
    · exact .inl eq
    · exact .inr (.inl (ih _ _ ml))
    · exact .inr (.inr (jh _ _ mr))

private theorem kept_distinct (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) :
    ∀r∈F.keptRows C xs b,r.Nodup := by
  induction F generalizing xs b with
  | empty | port => simp [keptRows]
  | node l s d r ih jh =>
    intro row mem
    simp only [keptRows,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|ml|mr
    · exact marks_distinct ..
    · exact ih _ _ _ ml
    · exact jh _ _ _ mr

theorem kept_complement (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) (gs : List Span) :
    F.fine.genGroupCost C xs b gs =
      ((F.keptRows C xs b).map (contacts gs)).sum + F.atomInside C xs b gs := by
  induction F generalizing xs b with
  | empty => simp [fine,keptRows,atomInside,Tree.genGroupCost,Tree.genRows]
  | port => simp [fine,keptRows,atomInside]
  | node l s d r ih jh =>
    simp only [fine,Tree.genGroupCost,Tree.genRows,keptRows,atomInside,List.map_cons,
      List.map_append,List.sum_cons,List.sum_append]
    simp only [Tree.genGroupCost] at ih jh
    rw [ih,jh];omega

private theorem count_add (fs : List Nat) (b m n : Nat) :
    BranchSpans.count fs b (m+n)=BranchSpans.count fs b m+BranchSpans.count fs (b+m) n := by
  change (fs.filter (fun k=>decide (b≤k ∧ k<b+(m+n)))).length =
    (fs.filter (fun k=>decide (b≤k ∧ k<b+m))).length+
    (fs.filter (fun k=>decide (b+m≤k ∧ k<b+m+n))).length
  induction fs with
  | nil => rfl
  | cons k fs ih =>
    simp only [Bool.decide_and] at ih
    by_cases a : b≤k ∧ k<b+m
    · have c : b≤k ∧ k<b+(m+n) := by omega
      have e : ¬(b+m≤k ∧ k<b+m+n) := by omega
      simp [a,c,e] at ⊢;omega
    · by_cases e : b+m≤k ∧ k<b+m+n
      · have c : b≤k ∧ k<b+(m+n) := by omega
        simp [c,e] at ⊢;omega
      · have c : ¬(b≤k ∧ k<b+(m+n)) := by omega
        simp [a,c,e] at ⊢;omega

private theorem count_whole (fs : List Nat) (b n : Nat) : BranchSpans.count fs b n≤fs.length :=
  List.length_filter_le _ _

private theorem count_at (fs : List Nat) (p : Nat) (m : p∈fs) : 1≤BranchSpans.count fs p 1 := by
  change 0<(fs.filter (fun k=>decide (p≤k ∧ k<p+1))).length
  apply List.length_pos_iff.mpr
  intro empty
  have h : p∈fs.filter (fun k=>decide (p≤k ∧ k<p+1)) := List.mem_filter.mpr ⟨m,by simp⟩
  rw [empty] at h;exact List.not_mem_nil h

theorem support_tile_widths (F : Cut) (fs : List Nat) (b : Nat) :
    (F.tileWidths (BranchSpans.widths fs) b).flatten.length ≤
      F.high.size+F.ports+2*BranchSpans.count fs b F.fine.size := by
  induction F generalizing b with
  | empty => simp [tileWidths,high,fine,ports,Tree.size]
  | port l s d r =>
    let T := Tree.node l s d r
    have h := BranchSpans.spans_length fs b T.size
    simpa [tileWidths,high,fine,ports,Tree.size,BranchSpans.widths,T,Nat.add_comm] using h
  | node l s d r ih jh =>
    have a := ih b
    have e := jh (b+l.fine.size+1)
    simp only [tileWidths,List.flatten_append,List.flatten_cons,List.cons_append,List.nil_append,
      List.length_append,List.length_cons,high,ports,fine,Tree.size]
    rw [count_add fs b (l.fine.size+1) r.fine.size, count_add fs b l.fine.size 1]
    simp only [Nat.add_assoc] at e ⊢;omega

theorem support_tile_bank (F : Cut) (fs : List Nat) (b N : Nat) (xs : List Int) (dim : xs.length=F.fine.size) :
    F.tileBank (BranchSpans.widths fs) b xs ≤ 2*(F.high.size+F.ports+2*fs.length) := by
  let d := F.tiles (BranchSpans.widths fs) b xs
  have count := congrArg (fun z : List (List Nat)=>z.flatten.length) (tiles_spec (branchPolicy fs N) F b xs dim).1
  change (tierSizes d).flatten.length=_ at count
  have c : (DequeSplit.coarse d).flatten.length≤F.high.size+F.ports+2*fs.length := by
    rw [coarse_flat_tiers]
    change (d.flatten.map top).length≤_
    rw [List.length_map,←pieces_length d,count]
    have q := support_tile_widths F fs b
    have := count_whole fs b F.fine.size
    omega
  exact Nat.le_trans (bank_le _) (Nat.mul_le_mul_left 2 c)

private theorem row_singletons (fs : List Nat) (N : Nat) (row : List Nat)
    (nd : row.Nodup) (yes : ∀k∈row,k∈fs) (range : ∀k∈row,k<N) :
    row.length≤contacts (BranchSpans.spans fs 0 N) row := by
  let gs := BranchSpans.spans fs 0 N
  have cover := row_covered row gs (fun k mk=>BranchSpans.covers fs 0 N k (Nat.zero_le _) (by simpa using range k mk))
  apply Nat.le_trans cover
  apply sum_rows
  intro g mg
  rcases BranchSpans.span_homogeneous mg with single|empty
  · exact singleton_row single.1 row nd
  · have zero : rowFee g row=0 := by
      change (row.filter (fun k=>decide (g.holds k))).length=0
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro k mk
      simp only [decide_eq_true_eq]
      exact fun kg=>empty k kg (yes k mk)
    rw [zero];exact Nat.zero_le _

theorem high_le_support_count (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) (fs : List Nat)
    (dim : xs.length=F.fine.size) (incl : ∀row∈F.keptRows C xs b, ∀k∈row,k∈fs) :
    F.high.size≤BranchSpans.count fs b F.fine.size := by
  induction F generalizing xs b with
  | empty | port => simp [high,Tree.size]
  | node l s d r ih jh =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions xs _ _ dim
    let p := b+l.fine.size
    let ls := scanBack s (min (C.left p) x) L
    let rs := scanFrom s (min (C.right p) x) R
    have nls : ls.length=l.fine.size := by simp [ls,scanBack,nl]
    have nrs : rs.length=r.fine.size := by simp [rs,nr]
    have rows : (node l s d r).keptRows C (L++x::R) b =
      marks s b (ls++s::rs)::(l.keptRows C ls b++r.keptRows C rs (p+1)) := by simp [keptRows,ls,rs,p,←nl]
    rw [rows] at incl
    have a := ih ls b nls (fun row m=>incl row (by simp [m]))
    have e := jh rs (p+1) nrs (fun row m=>incl row (by simp [m]))
    have m : p∈marks s b (ls++s::rs) := by
      rw [marks_append];simp [marks,nls,p]
    have tip := count_at fs p (incl _ List.mem_cons_self _ m)
    simp only [high,fine,Tree.size]
    rw [count_add fs b (l.fine.size+1) r.fine.size, count_add fs b l.fine.size 1]
    dsimp only [p] at e tip
    simp only [Nat.add_assoc] at e ⊢;omega

def retainedCoefficient := 6*(Tree.runCoefficient+1)*(1+logPrice)+18

/-- Every retained genuine bill can be priced using a generalized execution
on the retained tree. Each distinct original touched rank has an absolute
additive tariff, independent of the price of the retained execution. -/
theorem retained_transfer (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) (fs : List Nat)
    (dim : xs.length=F.fine.size) (ord : F.fine.ordered) (fresh : F.fine.Fresh xs)
    (incl : ∀row∈F.keptRows C xs b, ∀k∈row,k∈fs) (B : Nat)
    (price : ∀E ys,ys.length=F.high.size→F.high.Fresh ys→F.high.genCost E ys 0≤B) :
    F.retainedVolume C xs b ≤ 18*fs.length+6*B := by
  by_cases none : F.high.size=0
  · cases F with
    | empty | port => simp [retainedVolume,keptRows]
    | node => simp [high,Tree.size] at none
  let N := b+F.fine.size
  let gs := BranchSpans.spans fs 0 N
  have uniq := kept_distinct F C xs b
  have rates := sum_rows (F.keptRows C xs b) List.length (contacts gs) (by
    intro row mr;apply row_singletons fs N row (uniq row mr) (incl row mr)
    intro k mk;exact (GenProjection.rows_ranks C F.fine xs b dim row (actual_rows F C xs b mr) k mk).2)
  change F.retainedVolume C xs b ≤ _ at rates
  obtain ⟨E,bill⟩ := atom_cut_high (branchPolicy fs N) F C xs b 0 dim (Nat.le_refl N) ord fresh
  rw [kept_complement] at bill
  have bankBound := support_tile_bank F fs b N xs dim
  have ns : F.high.size≤fs.length := Nat.le_trans (high_le_support_count F C xs b fs dim incl)
    (count_whole fs b F.fine.size)
  have po := ports_le F
  have sat := sat_le F
  let hs := tops (F.parts xs)
  have nhs : hs.length=F.coarse.size := by simpa [hs,tops,sizes] using congrArg List.length (parts_spec dim).1
  let state := tops (F.owned hs)
  have stateSize : state.length=F.high.size := by
    simpa [state,tops,sizes,owned_num] using congrArg List.length (owned_spec F hs nhs).1
  have cap := price E state stateSize (high_fresh F hs nhs (Fringe.Cut.coarse_fresh F xs dim fresh))
  change _≤F.atomInside C xs b gs+F.tileBank (BranchSpans.widths fs) b xs+6*F.high.genCost E state 0+2*F.ports at bill
  change (F.keptRows C xs b |>.map (contacts gs)).sum+F.atomInside C xs b gs≤_ at bill
  omega

theorem retained_bound (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) (fs : List Nat)
    (dim : xs.length=F.fine.size) (ord : F.fine.ordered) (fresh : F.fine.Fresh xs)
    (incl : ∀row∈F.keptRows C xs b, ∀k∈row,k∈fs) :
    F.retainedVolume C xs b ≤ retainedCoefficient*
      (fs.length+F.high.branchCount*(F.high.branchCount.log2+1)) := by
  let B:=(Tree.runCoefficient+1)*(1+logPrice)*
    (F.high.size+F.high.branchCount*(F.high.branchCount.log2+1))
  have h:=retained_transfer F C xs b fs dim ord fresh incl B (fun E ys fit cold=>
    gen_fork_log F.high E ys fit (high_ordered F (coarse_ordered F ord)) cold)
  have ns: F.high.size≤fs.length := Nat.le_trans (high_le_support_count F C xs b fs dim incl) (count_whole fs b F.fine.size)
  have paid := Nat.mul_le_mul_left ((Tree.runCoefficient+1)*(1+logPrice))
    (Nat.add_le_add_right ns (F.high.branchCount*(F.high.branchCount.log2+1)))
  dsimp [B] at h
  unfold retainedCoefficient
  rw [Nat.mul_assoc 6 (Tree.runCoefficient+1),Nat.add_mul,Nat.mul_assoc 6]
  have extra:=Nat.mul_le_mul_left 18 (Nat.le_add_right fs.length (F.high.branchCount*(F.high.branchCount.log2+1)))
  omega

theorem retained_support (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat)
    (dim : xs.length=F.fine.size) (ord : F.fine.ordered) (fresh : F.fine.Fresh xs) :
    F.retainedVolume C xs b≤retainedCoefficient*
      ((F.support C xs b).length+F.high.branchCount*(F.high.branchCount.log2+1)) := by
  apply retained_bound F C xs b _ dim ord fresh
  intro row hr k mk
  apply List.mem_eraseDups.mpr
  exact List.mem_flatten.mpr ⟨row,hr,mk⟩

#print axioms retained_support
end DequeSplit.Fringe.Cut
