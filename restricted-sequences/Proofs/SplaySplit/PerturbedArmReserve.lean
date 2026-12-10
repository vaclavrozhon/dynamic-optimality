import SplaySplit.PerturbedFarReserve
import SplaySplit.PerturbedQuiet
import SplayLaminar.CappedSpan
import SplayLaminar.PacketOwnTape

/-! Passive retirement, quiet rows, and genuine own rows for a colored
far reserve along a destructive split branch. Every matching is the exact
projection of the recorded real packing; the own increase is still five. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.Arm SplayLaminar.Arm.Capped SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem band_member {T : BinaryTree Nat} {lo hi y : Nat} (bst : T.IsBST)
    (m : y ∈ (clip lo hi T).inorder) : y ∈ T := by
  rw [clip_filter _ bst lo hi] at m
  exact mem_iff_mem_toKeyList.2 (List.mem_filter.1 m).1

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

/-- Raising the lower cutoff preserves every earlier exterior certificate. -/
theorem mark_weaken {s : Fin (n+1)} {lo lo' hi y : Nat} (lower : lo ≤ lo')
    (marked : H.markedAt s lo hi y) : H.markedAt s lo' hi y := by
  obtain ⟨u,ui,out,cert⟩ := marked
  exact ⟨u,ui,out.imp (fun less => less.trans_le lower) id,cert⟩

theorem passive (f : Nat → Nat) (C : Finset Nat) (K : Nat)
    (s : Fin (n + 1)) {lo lo' hi : Nat} (lower : lo ≤ lo') :
    H.reserve f C K s lo' hi ≤ H.reserve f C K s lo hi := by
  have less := passive_contour (H.tree s) (r := hi) lower
  have fs : farSet (clip lo' hi (H.tree s)) ⊆ farSet (clip lo hi (H.tree s)) := by
    intro y ym
    exact List.mem_toFinset.2 (less.subset (List.mem_toFinset.1 ym))
  have us : H.unmarkedFar s lo' hi ⊆ H.unmarkedFar s lo hi := by
    intro y ym
    obtain ⟨far, noMark⟩ := mem_filter.1 ym
    exact mem_filter.2 ⟨fs far, fun yes => noMark (H.mark_weaken lower yes)⟩
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (weak fs)) (weak us)

theorem quiet (f : Nat → Nat) (C : Finset Nat) (K : Nat)
    {lo hi : Nat} (bounds : lo ≤ hi) (i : Fin n)
    (out : H.query i < lo ∨ hi < H.query i) (kept : H.KeepsBand i lo hi)
    (empty : H.rowHits i lo hi = []) :
    H.reserve f C K i.succ lo hi ≤ H.reserve f C K i.castSucc lo hi := by
  have eq : clip lo hi (H.tree i.castSucc) = clip lo hi (H.tree i.succ) := by
    rw [kept]
    exact (H.packing i).quiet_shape (H.path i) (H.bst i.castSucc) (H.present i) out bounds empty
  have sub : H.unmarkedFar i.succ lo hi ⊆ H.unmarkedFar i.castSucc lo hi := by
    intro y ym
    obtain ⟨far, noMark⟩ := mem_filter.1 ym
    have present : y ∈ H.tree i.succ :=
      band_member (H.bst i.succ) ((spine_members _).2 _ (List.mem_toFinset.1 far))
    refine mem_filter.2 ⟨eq ▸ far, ?_⟩
    intro marked
    apply noMark (H.carry_mark marked present _)
    intro touch
    have range := clip_range lo hi _ y ((spine_members _).2 _ (List.mem_toFinset.1 far))
    have hit : y ∈ H.rowHits i lo hi :=
      List.mem_filter.2 ⟨touch, by simpa [inRange] using range⟩
    rw [empty] at hit
    exact List.not_mem_nil hit
  unfold reserve
  rw [eq]
  exact Nat.add_le_add_left (weak sub) _

theorem own (f : Nat → Nat) (C : Finset Nat) (K : Nat) {lo hi : Nat}
    (i : Fin n) (lower : lo ≤ H.query i) (upper : H.query i ≤ hi) (m : NearMatch)
    (before : m.before = clip (H.query i) hi (H.tree i.castSucc))
    (after_ : m.after = clip (H.query i + 1) hi (H.tree i.succ)) :
    H.reserve f C K i.succ (H.query i + 1) hi ≤ H.reserve f C K i.castSucc lo hi + 5 := by
  let x := H.query i
  let b := H.unmarkedFar i.castSucc x hi
  let a := H.unmarkedFar i.succ (x + 1) hi
  let gained := farSet m.after \ farSet m.before
  let touched := farSet m.after ∩ (nearKeys m).toFinset
  have ord : m.before.Ordered := before ▸ clip_order _ _ _ (H.bst i.castSucc)
  have cap : gained.card ≤ 1 := near_far_growth m
  have contacts : touched.card ≤ 2 := near_after_touched m ord
  have contained : a ⊆ (b ∪ gained) ∪ touched := by
    intro y ym
    obtain ⟨far, noMark⟩ := mem_filter.1 ym
    have present : y ∈ H.tree i.succ :=
      band_member (H.bst i.succ) ((spine_members _).2 _ (List.mem_toFinset.1 far))
    have atFar : y ∈ farSet m.after := after_ ▸ far
    by_cases oldFar : y ∈ farSet m.before
    · by_cases seen : y ∈ nearKeys m
      · exact mem_union_right _ (mem_inter.2 ⟨atFar, List.mem_toFinset.2 seen⟩)
      · refine mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨before ▸ oldFar, ?_⟩))
        intro marked
        apply noMark (H.mark_weaken (Nat.le_succ x) (H.carry_mark marked present _))
        intro physical
        apply seen
        have range := clip_range (x + 1) hi _ y ((spine_members _).2 _ (List.mem_toFinset.1 far))
        have bounds : x ≤ y ∧ y ≤ hi := ⟨(Nat.le_succ _).trans range.1, range.2⟩
        rw [←near_spine, before, ←own_left _ (H.bst i.castSucc) (H.present i) upper]
        exact List.mem_filter.2 ⟨physical, by simpa [inRange] using bounds⟩
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨atFar, oldFar⟩))
  have extra : a ⊆ b ∪ (gained ∪ touched) := by
    rw [←union_assoc]
    exact contained
  have unmarkedPrice := insert_charge (f := f) (C := C) (K := K) extra
  have added := card_union_le gained touched
  have sp : farSet m.after ⊆ farSet m.before ∪ gained := by
    intro y ym
    by_cases old : y ∈ farSet m.before
    · exact mem_union_left _ old
    · exact mem_union_right _ (mem_sdiff.2 ⟨ym, old⟩)
  have spinePrice := insert_charge (f := f) (C := C) (K := K) sp
  have initial := H.passive f C K i.castSucc (hi := hi) lower
  unfold reserve at initial ⊢
  rw [←after_]
  rw [←before] at initial
  change mass f C K (H.unmarkedFar i.succ (x + 1) hi) ≤
    mass f C K (H.unmarkedFar i.castSucc x hi) + (gained ∪ touched).card at unmarkedPrice
  dsimp only [x] at unmarkedPrice
  omega

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.passive
#print axioms SplaySplit.Perturbed.BranchTrace.quiet
#print axioms SplaySplit.Perturbed.BranchTrace.own
