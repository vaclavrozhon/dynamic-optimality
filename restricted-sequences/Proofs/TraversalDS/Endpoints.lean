module
public import TraversalDS.Recurrence
public import TraversalDS.Widths

/-! Cut immediately before and after the first and last physical column
of every name. A local, first, or last name now has at most one cell in
the corresponding group; all other cells enjoy a strict formation drop. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset
noncomputable section
variable {β : Type} [LinearOrder β] (M : Matrix β)

def tips (x : Int) : Finset β :=
  if h:(M.rowCols x).Nonempty then {(M.rowCols x).min' h,(M.rowCols x).max' h} else ∅

def endpoints := M.names.biUnion M.tips

theorem endpoint_count : M.endpoints.card≤2*M.names.card := by
  have two : ∀x∈M.names,(M.tips x).card≤2 := by
    intro x _;unfold tips;split
    · exact Finset.card_le_two
    · simp
  exact Nat.le_trans Finset.card_biUnion_le (by
    simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm] using Finset.sum_le_sum two)

private theorem surrounds (x : Int) (c : β) (xc : M.Cell x c) (outside : c∉M.endpoints) :
    ∃a∈M.endpoints,∃b∈M.endpoints,
      a∈M.cols ∧ b∈M.cols ∧ a<c ∧ c<b ∧ M.hit x a ∧ M.hit x b := by
  have mem : c∈M.rowCols x := Finset.mem_filter.mpr ⟨xc.2.1,xc.2.2⟩
  have non : (M.rowCols x).Nonempty := ⟨c,mem⟩
  let a := (M.rowCols x).min' non
  let b := (M.rowCols x).max' non
  have ea : a∈M.endpoints := Finset.mem_biUnion.mpr ⟨x,xc.1,by simp [tips,non,a]⟩
  have eb : b∈M.endpoints := Finset.mem_biUnion.mpr ⟨x,xc.1,by simp [tips,non,b]⟩
  have am : a∈M.rowCols x := Finset.min'_mem _ _
  have bm : b∈M.rowCols x := Finset.max'_mem _ _
  have ac : a≤c := Finset.min'_le _ _ mem
  have cb : c≤b := Finset.le_max' _ _ mem
  refine ⟨a,ea,b,eb,(Finset.mem_filter.mp am).1,(Finset.mem_filter.mp bm).1,
    lt_of_le_of_ne ac (fun eq=>outside (eq ▸ ea)),lt_of_le_of_ne cb (fun eq=>outside (eq ▸ eb)),
    (Finset.mem_filter.mp am).2,(Finset.mem_filter.mp bm).2⟩

def tipAxis := M.restrict M.names M.endpoints

def tipGroup (c : β) := 2*M.tipAxis.colRank c + (if c∈M.endpoints then 1 else 0)

theorem tip_mono : Monotone M.tipGroup := by
  intro c d cd
  by_cases eq : c=d
  · simp [eq]
  have lt : c<d := lt_of_le_of_ne cd eq
  have weak := M.tipAxis.colRank_mono cd
  by_cases cm : c∈M.endpoints
  · have st := M.tipAxis.colRank_strict cm lt
    unfold tipGroup
    by_cases dm : d∈M.endpoints <;> simp [cm,dm] <;> omega
  · unfold tipGroup
    by_cases dm : d∈M.endpoints <;> simp [cm,dm] <;> omega

def tipGroups : Grouping M where
  group := M.tipGroup
  labels := M.cols.image M.tipGroup
  monotone := M.tip_mono
  covers _ m := Finset.mem_image_of_mem _ m

theorem tip_groups_count : M.tipGroups.labels.card≤4*M.names.card+1 := by
  have sub : M.tipGroups.labels⊆Finset.range (2*M.endpoints.card+1) := by
    intro j m;obtain ⟨c,cm,rfl⟩ := Finset.mem_image.mp m
    apply Finset.mem_range.mpr
    by_cases em : c∈M.endpoints
    · have lt := M.tipAxis.colRank_lt em
      change M.tipAxis.colRank c<M.endpoints.card at lt
      simp [tipGroup,em];omega
    · have le : M.tipAxis.colRank c≤M.endpoints.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      simp [tipGroup,em];omega
  have q := Finset.card_le_card sub
  rw [Finset.card_range] at q
  have := M.endpoint_count
  omega

theorem tip_injective {c d : β} (cm : c∈M.endpoints) (dm : d∈M.endpoints)
    (same : M.tipGroup c=M.tipGroup d) : c=d := by
  have e : M.tipAxis.colRank c=M.tipAxis.colRank d := by simp [tipGroup,cm,dm] at same;omega
  exact M.tipAxis.colRank_inj cm dm e

private theorem tip_side {x : Int} {c : β} (cell : M.Cell x c) (missing : c∉M.endpoints) :
    M.tipGroups.BeforeGroup (M.tipGroup c) x ∧ M.tipGroups.AfterGroup (M.tipGroup c) x := by
  obtain ⟨a,am,b,bm,ac,bc,left,right,ah,bh⟩ := M.surrounds x c cell missing
  have al := M.tipAxis.colRank_strict am left
  have cr := M.tipAxis.colRank_mono (le_of_lt right)
  refine ⟨⟨a,ac,?_,ah⟩,⟨b,bc,?_,bh⟩⟩
  · change M.tipGroup a<M.tipGroup c
    simp [tipGroup,am,missing];omega
  · change M.tipGroup c<M.tipGroup b
    simp [tipGroup,bm,missing];omega

theorem tip_single (i : Nat) (X : Finset Int) (sub : X⊆M.names)
    (oneSide : ∀x∈X,¬M.tipGroups.BeforeGroup i x ∨ ¬M.tipGroups.AfterGroup i x) :
    (M.tipGroups.on X i).Tariff 1 0 := by
  let Q := M.tipGroups
  let T := Q.on X i
  have one (x : Int) (xm : x∈X) : (T.rowCols x).card≤1 := by
    have member (c : β) (mc : c∈T.rowCols x) : c∈M.endpoints ∧ M.tipGroup c=i := by
      obtain ⟨cb,ch⟩ := Finset.mem_filter.mp mc
      obtain ⟨cm,cq⟩ := Q.mem_band.mp cb
      refine ⟨?_,cq⟩
      by_contra missing
      obtain ⟨earlier,later⟩ := M.tip_side ⟨sub xm,cm,ch⟩ missing
      change M.tipGroup c=i at cq
      rw [cq] at earlier later
      exact (oneSide x xm).elim (fun h=>h earlier) (fun h=>h later)
    apply Finset.card_le_one.mpr
    intro c mc d md
    have ⟨cm,cg⟩ := member c mc
    have ⟨dm,dg⟩ := member d md
    exact M.tip_injective cm dm (cg.trans dg.symm)
  change T.mass≤1*X.card+0*(Q.band i).card
  rw [T.mass_row,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
  simpa only [T,Grouping.on,restrict,Finset.sum_const,smul_eq_mul,Nat.mul_one] using Finset.sum_le_sum one

theorem tip_local (i : Nat) : (M.tipGroups.on (M.tipGroups.locals i) i).Tariff 1 0 :=
  M.tip_single i _ (M.tipGroups.local_sub i) (fun _ h=>.inl (M.tipGroups.mem_locals.mp h).2.1)
theorem tip_first (i : Nat) : (M.tipGroups.on (M.tipGroups.starts i) i).Tariff 1 0 :=
  M.tip_single i _ (fun _ h=>M.tipGroups.global_sub (M.tipGroups.start_global i h))
    (fun _ h=>.inl (M.tipGroups.mem_starts.mp h).2.1)
theorem tip_last (i : Nat) : (M.tipGroups.on (M.tipGroups.ends i) i).Tariff 1 0 :=
  M.tip_single i _ (fun _ h=>M.tipGroups.global_sub (M.tipGroups.end_global i h))
    (fun _ h=>.inr (M.tipGroups.mem_ends.mp h).2.2)

end
end TraversalDS.Matrix
