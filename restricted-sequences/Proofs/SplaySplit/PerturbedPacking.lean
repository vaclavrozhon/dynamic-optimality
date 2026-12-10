import SplaySplit.MarkedSingles
import SplayTraversal.PhysicalGroups

/-! Actual source-to-root plans with optional nonterminal single rotations.
Each constructor consumes one or two consecutive original ancestor frames.
The frame order is closest to the source first. This is not a re-pairing of
an ordinary execution: `run` specifies the modified real rotations.

Only nonterminal singles are charged. The usual last single is free.
The local marked-single invoice is proved here; no global robust split
bound is asserted by this module. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Fringe

inductive Packing (α : Type) where
  | done
  | zig (f : Frame α) (rest : Packing α)
  | double (f g : Frame α) (rest : Packing α)

namespace Packing
variable {α : Type}

def frames : Packing α → List (Frame α)
  | .done => []
  | .zig f p => f :: p.frames
  | .double f g p => f :: g :: p.frames

def extraKeys : Packing α → List α
  | .done => []
  | .zig _ .done => []
  | .zig f p => f.key :: p.extraKeys
  | .double _ _ p => p.extraKeys

/-- The perturbation budget counts only a single with another ancestor
still above it. All double steps and the forced last single are free. -/
def extra (p : Packing α) : Nat := p.extraKeys.length

def run (t : BinaryTree α) : Packing α → BinaryTree α
  | .done => t
  | .zig f p => p.run (splayUp t [f])
  | .double f g p => p.run (splayUp t [f,g])

def groups (d : Dir) : Packing α → List (SplayTraversal.Physical.Group α)
  | .done => []
  | .zig f p => markSingle d f ++ p.groups d
  | .double f g p => markPair d f g ++ p.groups d

/-- The exact after-tree of the literal one- and two-frame rotation plan. -/
theorem run_groups (p : Packing α) (x : α) (l r : BinaryTree α) :
    p.run (.node x l r) = .node x
      ((p.groups .R).foldl (place .R) l)
      ((p.groups .L).foldl (place .L) r) := by
  induction p generalizing l r with
  | done => rfl
  | zig f p ih =>
    rw [run,splayUp_groups,ih]
    simp [groups,assemble,SplayTraversal.Physical.groups,List.foldl_append]
  | double f g p ih =>
    rw [run,splayUp_groups,ih]
    simp [groups,assemble,SplayTraversal.Physical.groups,List.foldl_append]

def ordinary : List (Frame α) → Packing α
  | [] => .done
  | [f] => .zig f .done
  | f :: g :: fs => .double f g (ordinary fs)

@[simp] theorem frames_ordinary (fs : List (Frame α)) : (ordinary fs).frames = fs := by
  induction fs using List.twoStepInduction <;> simp_all [ordinary,frames]

@[simp] theorem extra_ordinary (fs : List (Frame α)) : (ordinary fs).extra = 0 := by
  induction fs using List.twoStepInduction <;> simp_all [ordinary,extra,extraKeys]

theorem run_ordinary (t : BinaryTree α) (fs : List (Frame α)) :
    (ordinary fs).run t = splayUp t fs := by
  induction fs using List.twoStepInduction generalizing t with
  | nil => rfl
  | singleton f => simp [ordinary,run,splayUp]
  | cons_cons f g fs ih =>
    simpa only [ordinary,run,splayUp] using ih (splayUp t [f,g])

/-- All intermediate steps are rotations: the ordered key list is exactly
that of the original frame reassembly. -/
theorem run_keys (p : Packing α) (t : BinaryTree α) :
    (p.run t).toKeyList = (reassemble t p.frames).toKeyList := by
  induction p generalizing t with
  | done => rfl
  | zig f p ih =>
    exact (ih (splayUp t [f])).trans (by
      simpa only [frames,reassemble_cons,reassemble_nil] using
        reassemble_toKeyList_congr p.frames (toKeyList_splayUp t [f]))
  | double f g p ih =>
    exact (ih (splayUp t [f,g])).trans (by
      simpa only [frames,reassemble_cons,reassemble_nil] using
        reassemble_toKeyList_congr p.frames (toKeyList_splayUp t [f,g]))

theorem run_bst [LinearOrder α] (p : Packing α) (t : BinaryTree α)
    (bst : (reassemble t p.frames).IsBST) : (p.run t).IsBST :=
  IsBST_of_toKeyList_eq (p.run_keys t) bst

def tape (lo hi : Nat) : Packing Nat → Slice
  | .done => []
  | .zig f p => p.tape lo hi ++ taggedPair (select lo hi f.key) none
  | .double f g p => p.tape lo hi ++
      taggedPair (select lo hi f.key) (select lo hi g.key)

theorem tape_ordinary (lo hi : Nat) (fs : List (Frame Nat)) :
    (ordinary fs).tape lo hi = frameTape lo hi fs := by
  induction fs using List.twoStepInduction <;> simp_all [ordinary,tape,frameTape]

private theorem extra_zig_sub (f : Frame α) (p : Packing α) :
    p.extraKeys ⊆ (Packing.zig f p).extraKeys := by
  cases p <;> simp [extraKeys]

/-- A clipped single is either an actual paid nonterminal single, the
outermost path frame, or one endpoint of a genuine adjacent double whose
other endpoint is outside the clipped interval. -/
theorem singleton_reason (p : Packing Nat) {lo hi y : Nat}
    (h : (y,.single) ∈ p.tape lo hi) :
    y ∈ p.extraKeys ∨ Top y (rayKeys p.frames) ∨
      ∃ q, ¬(lo ≤ q ∧ q ≤ hi) ∧ Adjacent y q (rayKeys p.frames) := by
  induction p with
  | done => simp [tape] at h
  | zig f p ih =>
    rcases List.mem_append.mp h with old | new
    · rcases ih old with paid | top | ⟨q,out,adj⟩
      · exact .inl (extra_zig_sub f p paid)
      · right; left
        simpa [frames,rayKeys] using top_append top [f.key]
      · right; right
        exact ⟨q,out,by simpa [frames,rayKeys] using adjacent_append adj [f.key]⟩
    · have eq : y = f.key := by
        by_cases sel : lo ≤ f.key ∧ f.key ≤ hi
        · simpa [select,sel,taggedPair] using new
        · simp [select,sel,taggedPair] at new
      subst y
      cases p with
      | done => exact .inr (.inl ⟨[],rfl⟩)
      | zig g p => exact .inl (by simp [extraKeys])
      | double g k p => exact .inl (by simp [extraKeys])
  | double f g p ih =>
    rcases List.mem_append.mp h with old | new
    · rcases ih old with paid | top | ⟨q,out,adj⟩
      · exact .inl paid
      · right; left
        simpa [frames,rayKeys,List.append_assoc] using top_append top [g.key,f.key]
      · right; right
        exact ⟨q,out,by simpa [frames,rayKeys,List.append_assoc] using
          adjacent_append adj [g.key,f.key]⟩
    · obtain ⟨eq,out⟩ | ⟨eq,out⟩ := tagged_single new
      · exact .inr (.inr ⟨g.key,out,p.frames.map Frame.key |>.reverse,[],
          .inr (by simp [frames,rayKeys,eq,List.append_assoc])⟩)
      · exact .inr (.inr ⟨f.key,out,p.frames.map Frame.key |>.reverse,[],
          .inl (by simp [frames,rayKeys,eq,List.append_assoc])⟩)

end Packing

noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

/-- The ordinary three-single invoice gains at most one unit for each
physical nonterminal single frame in the current plan. -/
theorem cut_marked_singles_by_keys {T : BinaryTree Nat} {x lo hi : Nat}
    (bst : T.IsBST) (has : x ∈ T) (p : Packing Nat)
    (path : p.frames = (descend T x).2) (out : x < lo ∨ hi < x)
    (E : Finset Nat) (seen : ∀ y ∈ E, y ∈ hitsIn lo hi T x)
    (marked : ∀ y ∈ E, SplaySplit.CutMarked T lo hi y)
    (single : ∀ y ∈ E, (y,.single) ∈ p.tape lo hi) :
    E.card ≤ 3 + (E ∩ p.extraKeys.toFinset).card := by
  let bad := E ∩ p.extraKeys.toFinset
  let U := E.filter (fun y => ¬Extreme y (hitsIn lo hi T x) ∧ y ∉ bad)
  have us : U ⊆ E := filter_subset _ _
  have physical := visited_native bst has
  have inc (y : Nat) (ey : y ∈ E) : lo ≤ y ∧ y ≤ hi := by
    simpa [inRange] using (List.mem_filter.mp (seen y ey)).2
  have inner (y : Nat) (uy : y ∈ U) : ∃ q, between q y x ∧ q ∈ visited T x ∧
      Adjacent y q (visited T x) := by
    obtain ⟨ey,notEnd,unpaid⟩ := mem_filter.mp uy
    rcases p.singleton_reason (single y ey) with paid | top | ⟨q,beyond,raw⟩
    · exact False.elim (unpaid (mem_inter.mpr ⟨ey,List.mem_toFinset.mpr paid⟩))
    · apply False.elim (notEnd (top_extreme bst out (inc y ey) _))
      rw [physical,←path]
      exact top_append top _
    · rw [path] at raw
      have qn := frame_not_source bst (native_adj_hits raw).2
      have adj : Adjacent y q (visited T x) := by
        rw [physical]
        exact adjacent_append raw _
      have opposite : between q y x := by
        by_contra outside
        exact notEnd (mixed_edge_extreme bst out (inc y ey) beyond
          (by unfold between at *; tauto) qn adj)
      exact ⟨q,opposite,(native_adj_hits adj).2,adj⟩
  have one := one_cut_opposite bst out U (fun y u => inc y (us u))
    (fun y u => marked y (us u)) (fun y u => (List.mem_filter.mp (seen y (us u))).1) inner
  let Z := E.filter (fun y => Extreme y (hitsIn lo hi T x))
  have two := extreme_count Z (hitsIn lo hi T x)
    (fun y h => seen y (mem_filter.mp h).1) (fun y h => (mem_filter.mp h).2)
  have sub : E ⊆ U ∪ Z ∪ bad := by
    intro y ey
    by_cases ext : Extreme y (hitsIn lo hi T x)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ey,ext⟩))
    · by_cases paid : y ∈ bad
      · exact mem_union_right _ paid
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ey,ext,paid⟩))
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  change E.card ≤ 3 + bad.card
  omega

theorem cut_marked_singles {T : BinaryTree Nat} {x lo hi : Nat}
    (bst : T.IsBST) (has : x ∈ T) (p : Packing Nat)
    (path : p.frames = (descend T x).2) (out : x < lo ∨ hi < x)
    (E : Finset Nat) (seen : ∀ y ∈ E, y ∈ hitsIn lo hi T x)
    (marked : ∀ y ∈ E, SplaySplit.CutMarked T lo hi y)
    (single : ∀ y ∈ E, (y,.single) ∈ p.tape lo hi) : E.card ≤ 3 + p.extra := by
  have price := cut_marked_singles_by_keys bst has p path out E seen marked single
  have budget : (E ∩ p.extraKeys.toFinset).card ≤ p.extra :=
    (Finset.card_le_card Finset.inter_subset_right).trans (List.toFinset_card_le _)
  omega

end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.run_groups
#print axioms SplaySplit.Perturbed.Packing.run_ordinary
#print axioms SplaySplit.Perturbed.Packing.run_keys
#print axioms SplaySplit.Perturbed.Packing.run_bst
#print axioms SplaySplit.Perturbed.Packing.singleton_reason
#print axioms SplaySplit.Perturbed.cut_marked_singles_by_keys
#print axioms SplaySplit.Perturbed.cut_marked_singles
