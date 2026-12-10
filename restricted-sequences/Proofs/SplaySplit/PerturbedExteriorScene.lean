import SplaySplit.PerturbedMarking
import SplayTraversal.FringeColorState

/-! Both exterior directions have an exact matching on the actual
perturbed after-tree. Interior color survivors use only that matching,
its true contacts, and the actual before/after surface geometry. -/
namespace SplaySplit.Perturbed.Packing
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler Finset
noncomputable section

theorem scene_match {T : BinaryTree Nat} {x lo hi : Nat}
    (p : SplaySplit.Perturbed.Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (out : x < lo ∨ hi < x) (bounds : lo ≤ hi) :
    ∃ m : Matching, m.before = sided x lo (clip lo hi T) ∧
      m.after = sided x lo (clip lo hi (p.finish T x)) ∧
      SplayTraversal.Fringe.tape m = p.tape lo hi ∧ contacts m = hitsIn lo hi T x := by
  rcases out with near | far
  · simpa [sided,near] using p.genuine_tape_left path bst has near bounds
  · simpa [sided,show ¬x < lo by omega] using p.genuine_tape_right path bst has far bounds

theorem cell_survivors {T : BinaryTree Nat} {x lo hi : Nat}
    (p : SplaySplit.Perturbed.Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (bounds : lo ≤ hi) (out : x < lo ∨ hi < x)
    (f : Nat → Nat) (mono : Monotone f) (q : Matching) (U : Finset Nat)
    (pre : q.before = sided x lo (clip lo hi T))
    (post : q.after = sided x lo (clip lo hi (p.finish T x)))
    (names : contacts q = hitsIn lo hi T x) {c : Nat}
    (active : c ∈ colors f (contacts q))
    (inner : c ∉ (endpointSet (hitsIn lo hi T x)).image f) :
    (fiber f c (surfaceSet (clip lo hi (p.finish T x)) ∩ U)).card ≤
      winCount (cell f q c) + singleCount (cell f q c) := by
  let keep := (cell f q c).filter (fun a => a.2 != .lose)
  have uniq : q.before.inorder.Nodup := by
    rw [pre]
    have old : (clip lo hi T).inorder.Nodup :=
      (clip_order lo hi T bst).imp (fun h => Nat.ne_of_lt h)
    by_cases near : x < lo <;> simpa [sided,near,reverse_inorder] using old
  have sub : fiber f c (surfaceSet (clip lo hi (p.finish T x)) ∩ U) ⊆
      (keep.map Prod.fst).toFinset := by
    intro y hy
    obtain ⟨inPost,fc⟩ := mem_fiber.mp hy
    have surface := mem_surface.mp (mem_inter.mp inPost).1
    have mid := outside_edges_middle mono (names ▸ active) inner fc
    have seen := full_middle bst bounds out (p.surface_after path bst has out bounds surface) mid
    have origin : y ∈ (SplayTraversal.Fringe.tape q).map Prod.fst := by
      rw [SplayTraversal.Fringe.tape_keys,names]; exact seen
    obtain ⟨⟨k,r⟩,member,eq⟩ := List.mem_map.mp origin
    change k = y at eq
    subst k
    have good : r ≠ .lose := by
      rintro rfl
      have matchSurface : OnSurface y q.after := by
        rw [post]
        by_cases near : x < lo <;> simpa [sided,near] using surface
      exact middle_not_extreme mid
        (touched_extreme bst out bounds (names ▸ surviving_loser q uniq member matchSurface))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(y,r),List.mem_filter.mpr
      ⟨mem_colored.mpr ⟨member,fc⟩,by simpa using good⟩,rfl⟩)
  have count := (card_le_card sub).trans (List.toFinset_card_le _)
  simpa [keep,retained_count] using count

end
end SplaySplit.Perturbed.Packing
#print axioms SplaySplit.Perturbed.Packing.scene_match
#print axioms SplaySplit.Perturbed.Packing.cell_survivors
