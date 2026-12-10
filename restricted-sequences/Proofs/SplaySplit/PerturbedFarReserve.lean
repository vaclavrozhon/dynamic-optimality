import SplaySplit.PerturbedMarking
import SplayLaminar.CappedPairCost
import SplayLaminar.CappedRow

/-! Colored far-side invoices on a literal destructive split branch.
The selected daughter must retain the interval being priced. Markers
are restricted to surviving physical subtrees; the only new fee is the number of actual extra-single keys
in the charged interval. No prior-pivot receipt fee is assumed. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayLaminar.Arm SplayLaminar.Arm.Capped
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem clip_member {T : BinaryTree Nat} {lo hi y : Nat} (bst : T.IsBST)
    (m : y ∈ (clip lo hi T).inorder) : y ∈ T := by
  rw [clip_filter _ bst lo hi] at m
  exact mem_iff_mem_toKeyList.2 (List.mem_filter.1 m).1

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def rowHits (i : Fin n) (lo hi : Nat) := hitsIn lo hi (H.tree i.castSucc) (H.query i)
def positive (i : Fin n) (lo hi : Nat) := if H.rowHits i lo hi = [] then 0 else 1

/-- Charge only actual extra-single keys in this physical interval. -/
def singleFee (i : Fin n) (lo hi : Nat) : Nat :=
  ((H.rowHits i lo hi).toFinset ∩ (H.packing i).extraKeys.toFinset).card

/-- Equality of the true clipped state and the intermediate post-Splay
state. It holds when the retained daughter contains this interval. -/
def KeepsBand (i : Fin n) (lo hi : Nat) : Prop :=
  clip lo hi (H.tree i.succ) = clip lo hi ((H.packing i).finish (H.tree i.castSucc) (H.query i))

def unmarkedFar (s : Fin (n + 1)) (lo hi : Nat) :=
  (farSet (clip lo hi (H.tree s))).filter (fun y => ¬H.markedAt s lo hi y)

def reserve (f : Nat → Nat) (C : Finset Nat) (K : Nat)
    (s : Fin (n + 1)) (lo hi : Nat) : Nat :=
  2 * mass f C K (farSet (clip lo hi (H.tree s))) + mass f C K (H.unmarkedFar s lo hi)

theorem reserve_start (f : Nat → Nat) (C : Finset Nat) (K : Nat)
    (s : Fin (n + 1)) (lo hi : Nat) : H.reserve f C K s lo hi ≤ 3 * (C.card * K) := by
  unfold reserve
  have first := start f C K (farSet (clip lo hi (H.tree s)))
  have second := start f C K (H.unmarkedFar s lo hi)
  omega

theorem unmarked_after {lo hi : Nat} (bounds : lo ≤ hi) (i : Fin n)
    (out : hi < H.query i) (kept : H.KeepsBand i lo hi) :
    H.unmarkedFar i.succ lo hi ⊆
      (H.unmarkedFar i.castSucc lo hi \ (H.rowHits i lo hi).toFinset) ∪
        endpointSet (H.rowHits i lo hi) := by
  let xs := H.rowHits i lo hi
  let pre := H.tree i.castSucc
  obtain ⟨m, before, after_, _, _⟩ := (H.packing i).genuine_tape_right (H.path i) (H.bst i.castSucc)
    (H.present i) out bounds
  intro y post
  obtain ⟨onSpine, noMark⟩ := mem_filter.1 post
  have ym : y ∈ H.tree i.succ :=
    clip_member (H.bst i.succ) ((spine_members _).2 _ (List.mem_toFinset.1 onSpine))
  have atFar : y ∈ farSet (clip lo hi ((H.packing i).finish pre (H.query i))) := kept ▸ onSpine
  have surface : OnSurface y (clip lo hi ((H.packing i).finish pre (H.query i))) := .inl (List.mem_toFinset.1 atFar)
  by_cases seen : y ∈ xs
  · exact mem_union_right _ (mem_filter.2 ⟨List.mem_toFinset.2 seen,
      (H.packing i).unmarked_survivor (H.path i) (H.bst i.castSucc) (H.present i) (.inr out) bounds seen surface
        (fun fresh => noMark (H.now_mark (.inr out) ym fresh))⟩)
  · have oldFar : y ∈ farSet (clip lo hi pre) := before ▸ far_sub m (after_ ▸ atFar)
    refine mem_union_left _ (mem_sdiff.2 ⟨mem_filter.2 ⟨oldFar, ?_⟩,
      fun present => seen (List.mem_toFinset.1 present)⟩)
    intro marked
    apply noMark (H.carry_mark marked ym _)
    intro touched
    have within := clip_range lo hi _ y ((spine_members _).2 _ (List.mem_toFinset.1 atFar))
    exact seen (List.mem_filter.2 ⟨touched, by simpa [inRange] using within⟩)

theorem far_row (f : Nat → Nat) (mono : Monotone f) (C : Finset Nat) (K : Nat)
    {lo hi : Nat} (bounds : lo ≤ hi) (i : Fin n) (out : hi < H.query i)
    (kept : H.KeepsBand i lo hi) (cover : ∀ y ∈ H.rowHits i lo hi, f y ∈ C) :
    (K + 1) * (price f K (farSet (clip lo hi (H.tree i.castSucc))) (H.rowHits i lo hi) +
      H.reserve f C K i.succ lo hi) ≤
    (K + 1) * (H.reserve f C K i.castSucc lo hi + 7 * H.positive i lo hi + H.singleFee i lo hi) +
      2 * (H.rowHits i lo hi).length := by
  let tree := H.tree i.castSucc
  let xs := H.rowHits i lo hi
  let spine := farSet (clip lo hi tree)
  let un := H.unmarkedFar i.castSucc lo hi
  let later := H.unmarkedFar i.succ lo hi
  obtain ⟨m, before, after_, tapeEq, contactsEq⟩ := (H.packing i).genuine_tape_right (H.path i)
    (H.bst i.castSucc) (H.present i) out bounds
  change contacts m = xs at contactsEq
  have ord : m.before.Ordered := before ▸ clip_order _ _ _ (H.bst i.castSucc)
  have pair := pair_cost f mono C K m ord (contactsEq ▸ cover)
  have dense := matching_heavy f mono K m ord
  rw [before, after_, contactsEq] at pair
  rw [before, contactsEq] at dense
  let singles := thinList f K spine (singleKeys m)
  let Q := singles.toFinset
  let G := Q.filter (fun y => H.markedAt i.castSucc lo hi y)
  let D := Q.filter (fun y => ¬H.markedAt i.castSucc lo hi y)
  have shape (y : Nat) (ym : y ∈ Q) :
      y ∈ singleKeys m ∧ (fiber f (f y) spine).card ≤ K := by
    obtain ⟨ys, thin⟩ := List.mem_filter.1 (List.mem_toFinset.1 ym)
    exact ⟨ys, of_decide_eq_true thin⟩
  have seen (y : Nat) (ym : y ∈ Q) : y ∈ xs :=
    contactsEq ▸ (single_sublist m).subset (shape y ym).1
  have nodup : (contacts m).Nodup := contactsEq ▸ hits_nodup (H.bst i.castSucc) (.inr out) bounds
  have count : Q.card = singles.length :=
    List.toFinset_card_of_nodup (((single_sublist m).nodup nodup).filter _)
  have good := H.marked_singles (.inr out) G
    (fun y h => seen y (mem_filter.1 h).1)
    (fun _ h => (mem_filter.1 h).2)
    (fun y h => tapeEq ▸ mem_singleKeys.1 (shape y (mem_filter.1 h).1).1)
  have emptyGood : xs = [] → G.card = 0 := by
    intro empty
    apply card_eq_zero.2
    exact eq_empty_iff_forall_notMem.2 (fun y h => by
      simpa [empty] using seen y (mem_filter.1 h).1)
  let fee := H.singleFee i lo hi
  have feeBound : (G ∩ (H.packing i).extraKeys.toFinset).card ≤ fee := by
    apply card_le_card
    intro y ym
    obtain ⟨inG,extra⟩ := mem_inter.mp ym
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr (seen y (mem_filter.mp inG).1),extra⟩
  have goodPrice : G.card ≤ 3 * H.positive i lo hi + fee := by
    change G.card ≤ 3 * (if xs = [] then 0 else 1) + fee
    split
    next empty => rw [emptyGood empty]; omega
    next _ => omega
  have ds : D ⊆ un := by
    intro y yh
    obtain ⟨ym, noMark⟩ := mem_filter.1 yh
    refine mem_filter.2 ⟨List.mem_toFinset.2 ?_, noMark⟩
    exact (prefix_from_right tree (H.bst i.castSucc) out bounds).subset (seen y ym)
  have old : un ⊆ spine := filter_subset _ _
  have sub : later ⊆ (un \ D) ∪ endpointSet xs := by
    intro y yh
    rcases mem_union.1 (H.unmarked_after bounds i out kept yh) with untouched | endpoint
    · obtain ⟨member, missed⟩ := mem_sdiff.1 untouched
      exact mem_union_left _ (mem_sdiff.2 ⟨member, fun h =>
        missed (List.mem_toFinset.2 (seen y (mem_filter.1 h).1))⟩)
    · exact mem_union_right _ endpoint
  have unbill := thin_drop_with_ends (f := f) (C := C) (K := K) sub ds
    (fun y h => cover y (seen y (mem_filter.1 h).1))
    (fun y h => (card_le_card (filter_subset_filter _ old)).trans (shape y (mem_filter.1 h).1).2)
  have endsPrice : (endpointSet xs).card ≤ 2 * H.positive i lo hi := by
    change (endpointSet xs).card ≤ 2 * (if xs = [] then 0 else 1)
    have ends := endpoints_le xs
    split <;> simp_all
  have partition : G.card + D.card = Q.card :=
    card_filter_add_card_filter_not (s := Q) (p := fun y => H.markedAt i.castSucc lo hi y)
  let heavyCount := (heavy f K spine xs.toFinset).card
  let volume := xs.length
  let pos := H.positive i lo hi
  have unscaled :
      price f K spine xs + H.reserve f C K i.succ lo hi ≤
      H.reserve f C K i.castSucc lo hi + 5 * pos + 2 * heavyCount + fee := by
    unfold reserve
    rw [kept]
    change (thinList f K spine xs).length + heavyCount +
      (2 * mass f C K (farSet (clip lo hi ((H.packing i).finish tree (H.query i)))) + mass f C K later) ≤
      2 * mass f C K spine + mass f C K un + 5 * pos + 2 * heavyCount + fee
    change (thinList f K spine xs).length + 2 * mass f C K (farSet (clip lo hi ((H.packing i).finish tree (H.query i)))) ≤
      2 * mass f C K spine + singles.length + heavyCount at pair
    change G.card ≤ 3 * pos + fee at goodPrice
    change (endpointSet xs).card ≤ 2 * pos at endsPrice
    omega
  change (K + 1) * heavyCount ≤ volume + (K + 1) * pos at dense
  have first := Nat.mul_le_mul_left (K + 1) unscaled
  have second := Nat.mul_le_mul_left 2 dense
  change (K + 1) * (price f K spine xs + H.reserve f C K i.succ lo hi) ≤
    (K + 1) * (H.reserve f C K i.castSucc lo hi + 7 * pos + fee) + 2 * volume
  nlinarith only [first, second]

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.unmarked_after
#print axioms SplaySplit.Perturbed.BranchTrace.far_row
