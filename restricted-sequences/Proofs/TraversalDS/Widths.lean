module
public import TraversalDS.Grouping

/-! Gap-insensitive grouping of arbitrary finite ordered column labels:
the width is measured in occupied support columns. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset
noncomputable section
variable {β : Type} [LinearOrder β] (M : Matrix β)

def colRank (c : β) := (M.cols.filter (fun x=>x<c)).card

theorem colRank_mono : Monotone M.colRank := by
  intro x y le
  apply Finset.card_le_card
  intro z hz;obtain ⟨zm,lt⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨zm,lt_of_lt_of_le lt le⟩

theorem colRank_lt {c : β} (cm : c∈M.cols) : M.colRank c<M.cols.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.2
  exact ⟨c,cm,by simp⟩

theorem colRank_strict {c d : β} (cm : c∈M.cols) (lt : c<d) : M.colRank c<M.colRank d := by
  apply Finset.card_lt_card
  have sub : (M.cols.filter (fun x=>x<c))⊆(M.cols.filter (fun x=>x<d)) := by
    intro x mem;obtain ⟨xm,xc⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨xm,xc.trans lt⟩
  apply (Finset.ssubset_iff_of_subset sub).2
  exact ⟨c,Finset.mem_filter.mpr ⟨cm,lt⟩,by simp⟩

theorem colRank_inj {c d : β} (cm : c∈M.cols) (dm : d∈M.cols) (eq : M.colRank c=M.colRank d) : c=d := by
  rcases lt_trichotomy c d with lt|e|lt
  · exact False.elim ((M.colRank_strict cm lt).ne eq)
  · exact e
  · exact False.elim ((M.colRank_strict dm lt).ne eq.symm)

def uniform (w : Nat) : Grouping M where
  group c := M.colRank c/w
  labels := M.cols.image (fun c=>M.colRank c/w)
  covers _ mc := Finset.mem_image_of_mem _ mc
  monotone _ _ le := Nat.div_le_div_right (M.colRank_mono le)

theorem uniform_cols {w : Nat} (wp : 0<w) (i : Nat) : ((M.uniform w).band i).card≤w := by
  let Q := M.uniform w
  let f := fun c=>M.colRank c%w
  have img : (Q.band i).image f ⊆ Finset.range w := by
    intro t m;obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_range.mpr (Nat.mod_lt _ wp)
  have inj : Set.InjOn f (Q.band i) := by
    intro c mc d md eq
    obtain ⟨cm,cg⟩ := Q.mem_band.mp mc
    obtain ⟨dm,dg⟩ := Q.mem_band.mp md
    change M.colRank c/w=i at cg
    change M.colRank d/w=i at dg
    apply M.colRank_inj cm dm
    have a := Nat.mod_add_div (M.colRank c) w
    have b := Nat.mod_add_div (M.colRank d) w
    change M.colRank c%w=M.colRank d%w at eq
    rw [cg] at a;rw [dg] at b;omega
  simpa only [Finset.card_image_of_injOn inj,Finset.card_range] using Finset.card_le_card img

theorem uniform_labels (w : Nat) : (M.uniform w).labels.card≤M.cols.card := Finset.card_image_le

theorem uniform_small_labels {w g : Nat} (wp : 0<w) (enough : M.cols.card≤g*w) :
    (M.uniform w).labels.card≤g := by
  have sub : (M.uniform w).labels⊆Finset.range g := by
    intro i m;obtain ⟨c,cm,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul wp).2 (Nat.lt_of_lt_of_le (M.colRank_lt cm) enough))
  simpa using Finset.card_le_card sub

theorem uniform_area {w : Nat} (wp : 0<w) :
    (M.uniform w).labels.card*w≤M.cols.card+w := by
  have enough : M.cols.card≤(M.cols.card/w+1)*w := by
    have h := Nat.mod_add_div M.cols.card w
    have t := Nat.mod_lt M.cols.card wp
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (M.cols.card/w) w];omega
  have bound := M.uniform_small_labels wp enough
  have d := Nat.div_mul_le_self M.cols.card w
  have a := Nat.mul_le_mul_right w bound
  rw [Nat.add_mul,Nat.one_mul] at a
  omega

#print axioms uniform_area
end
end TraversalDS.Matrix
