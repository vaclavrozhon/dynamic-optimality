import SplaySplit.PerturbedFarReserve
import SplaySplit.PerturbedExteriorScene
import SplayTraversal.FringeColorState

/-! Two-sided surface and marker state for a retained interval on a
literal destructive split branch. Both approach directions are allowed. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def supportSurface (U : Finset Nat) (s : Fin (n + 1)) (lo hi : Nat) :=
  surfaceSet (clip lo hi (H.tree s)) ∩ U

def supportBad (U : Finset Nat) (s : Fin (n + 1)) (lo hi : Nat) :=
  (H.supportSurface U s lo hi).filter (fun y => ¬H.markedAt s lo hi y)

@[simp] theorem mem_supportSurface {lo hi y : Nat} {U : Finset Nat} {s : Fin (n + 1)} :
    y ∈ H.supportSurface U s lo hi ↔ OnSurface y (clip lo hi (H.tree s)) ∧ y ∈ U := by
  simp [supportSurface]

@[simp] theorem mem_supportBad {lo hi y : Nat} {U : Finset Nat} {s : Fin (n + 1)} :
    y ∈ H.supportBad U s lo hi ↔ y ∈ H.supportSurface U s lo hi ∧ ¬H.markedAt s lo hi y := by
  simp [supportBad]

theorem surface_member {s : Fin (n + 1)} {lo hi y : Nat}
    (surface : OnSurface y (clip lo hi (H.tree s))) : y ∈ H.tree s := by
  have member : y ∈ (clip lo hi (H.tree s)).inorder :=
    surface.elim (fun m => (spine_members _).2 _ m) (fun m => (spine_members _).1 _ m)
  rw [clip_filter _ (H.bst s) lo hi] at member
  exact mem_iff_mem_toKeyList.2 (List.mem_filter.1 member).1

theorem support_shrink {lo hi : Nat} (bounds : lo ≤ hi) (i : Fin n)
    (out : H.query i < lo ∨ hi < H.query i) (kept : H.KeepsBand i lo hi) (U : Finset Nat) :
    H.supportSurface U i.succ lo hi ⊆ H.supportSurface U i.castSucc lo hi := by
  intro y ym
  obtain ⟨surface, member⟩ := (H.mem_supportSurface).1 ym
  have post : OnSurface y (clip lo hi ((H.packing i).finish (H.tree i.castSucc) (H.query i))) := kept ▸ surface
  exact (H.mem_supportSurface).2
    ⟨(H.packing i).surface_after (H.path i) (H.bst i.castSucc) (H.present i) out bounds post, member⟩

theorem middle_marked_next {lo hi y : Nat} (i : Fin n)
    (out : H.query i < lo ∨ hi < H.query i) (bounds : lo ≤ hi)
    (kept : H.KeepsBand i lo hi) (mid : middle y (H.rowHits i lo hi))
    (surface : OnSurface y (clip lo hi (H.tree i.succ))) : H.markedAt i.succ lo hi y := by
  have post : OnSurface y (clip lo hi ((H.packing i).finish (H.tree i.castSucc) (H.query i))) := kept ▸ surface
  have before := (H.packing i).surface_after (H.path i) (H.bst i.castSucc) (H.present i) out bounds post
  have touch := full_middle (H.bst i.castSucc) bounds out before mid
  apply H.now_mark out (H.surface_member surface)
  by_contra missed
  exact middle_not_extreme mid
    ((H.packing i).unmarked_survivor (H.path i) (H.bst i.castSucc) (H.present i) out bounds touch post missed)

theorem support_bad_growth {lo hi : Nat} (bounds : lo ≤ hi) (i : Fin n)
    (out : H.query i < lo ∨ hi < H.query i) (kept : H.KeepsBand i lo hi)
    (U : Finset Nat) (f : Nat → Nat) (c : Nat) :
    (fiber f c (H.supportBad U i.succ lo hi)).card ≤
      (fiber f c (H.supportBad U i.castSucc lo hi)).card +
        (fiber f c (endpointSet (H.rowHits i lo hi))).card := by
  let xs := H.rowHits i lo hi
  let B1 := H.supportBad U i.succ lo hi
  let B0 := H.supportBad U i.castSucc lo hi
  have sub : fiber f c B1 ⊆ (fiber f c B0) ∪ fiber f c (endpointSet xs) := by
    intro y m1
    obtain ⟨bad, eq⟩ := mem_fiber.1 m1
    obtain ⟨s1, noMark⟩ := (H.mem_supportBad).1 bad
    have s0 := H.support_shrink bounds i out kept U s1
    have surface := ((H.mem_supportSurface).1 s1).1
    have present := H.surface_member surface
    have post : OnSurface y (clip lo hi ((H.packing i).finish (H.tree i.castSucc) (H.query i))) := kept ▸ surface
    by_cases touched : y ∈ xs
    · apply mem_union_right
      apply mem_fiber.2
      exact ⟨mem_filter.2 ⟨List.mem_toFinset.2 touched,
        (H.packing i).unmarked_survivor (H.path i) (H.bst i.castSucc) (H.present i) out bounds touched post
          (fun fresh => noMark (H.now_mark out present fresh))⟩, eq⟩
    · apply mem_union_left
      apply mem_fiber.2
      refine ⟨(H.mem_supportBad).2 ⟨s0, ?_⟩, eq⟩
      intro old
      apply noMark (H.carry_mark old present _)
      intro visit
      have region : y ∈ (clip lo hi ((H.packing i).finish (H.tree i.castSucc) (H.query i))).inorder :=
        post.elim (fun m => (spine_members _).2 _ m) (fun m => (spine_members _).1 _ m)
      exact touched (List.mem_filter.2 ⟨visit, by simpa [inRange] using clip_range lo hi _ y region⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.support_shrink
#print axioms SplaySplit.Perturbed.BranchTrace.middle_marked_next
#print axioms SplaySplit.Perturbed.BranchTrace.support_bad_growth
