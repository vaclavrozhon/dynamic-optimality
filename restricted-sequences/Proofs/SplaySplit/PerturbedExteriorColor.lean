import SplaySplit.PerturbedExteriorState
import SplayTraversal.SparseColors

/-! A two-sided tunable colored exterior tariff for actual destructive
Splay, retaining the target interval and allowing either exterior side.
The initial credit uses the physical footprint, never a fresh dictionary. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def colorReserve (f : Nat → Nat) (U : Finset Nat) (s : Fin (n + 1)) (lo hi : Nat) :=
  2 * holding f (U.image f) (H.supportSurface U s lo hi) (H.supportBad U s lo hi)

theorem color_row {lo hi : Nat} (bounds : lo ≤ hi) (f : Nat → Nat) (mono : Monotone f)
    (U : Finset Nat) (i : Fin n) (out : H.query i < lo ∨ hi < H.query i)
    (kept : H.KeepsBand i lo hi) (sample : ∀ y ∈ H.rowHits i lo hi, y ∈ U) :
    (colors f (H.rowHits i lo hi)).card + H.colorReserve f U i.succ lo hi ≤
      H.colorReserve f U i.castSucc lo hi + 15 * H.positive i lo hi + 2 * H.singleFee i lo hi := by
  change clip lo hi (H.tree i.succ) = clip lo hi ((H.packing i).finish (H.tree i.castSucc) (H.query i)) at kept
  let tree := H.tree i.castSucc
  let xs := H.rowHits i lo hi
  obtain ⟨q, pre, post, tags, names⟩ := (H.packing i).scene_match (H.path i) (H.bst i.castSucc) (H.present i) out bounds
  change contacts q = xs at names
  have uniq : (contacts q).Nodup := names ▸ hits_nodup (H.bst i.castSucc) out bounds
  let G := (singleKeys q).toFinset.filter (fun y => H.markedAt i.castSucc lo hi y)
  have seenG : ∀ y ∈ G, y ∈ xs := by
    intro y ym
    rw [←names]
    exact (single_sublist q).subset (List.mem_toFinset.1 (mem_filter.1 ym).1)
  have gCost := H.marked_singles out G seenG (fun _ h => (mem_filter.1 h).2)
    (fun _ h => tags ▸ mem_singleKeys.1 (List.mem_toFinset.1 (mem_filter.1 h).1))
  have owned : (G ∩ (H.packing i).extraKeys.toFinset).card ≤ H.singleFee i lo hi := by
    apply card_le_card
    intro y ym
    exact mem_inter.2 ⟨List.mem_toFinset.2 (seenG y (mem_inter.1 ym).1),(mem_inter.1 ym).2⟩
  have goodPrice : G.card ≤ 3 * H.positive i lo hi + H.singleFee i lo hi := by
    by_cases empty : xs = []
    · have none : G = ∅ := eq_empty_iff_forall_notMem.2 (by
        intro y ym
        have yes := seenG y ym
        simp [empty] at yes)
      simp [none]
    · have price := gCost.trans (Nat.add_le_add_left owned 3)
      simpa [positive, show H.rowHits i lo hi ≠ [] from empty] using price
  have subs : ∀ y ∈ contacts q, y ∈ H.supportSurface U i.castSucc lo hi := by
    intro y ym
    rw [names] at ym
    exact (H.mem_supportSurface).2 ⟨visit_surface tree (H.bst i.castSucc) out bounds ym, sample y ym⟩
  let D : ColorBudget f q := {
    pre := H.supportSurface U i.castSucc lo hi
    post := H.supportSurface U i.succ lo hi
    badPre := H.supportBad U i.castSucc lo hi
    badPost := H.supportBad U i.succ lo hi
    ends := endpointSet xs
    good := G
    packed := native_packed (H.bst i.castSucc) bounds out f mono q names
    shrink := H.support_shrink bounds i out kept U
    growth := H.support_bad_growth bounds i out kept U f
    full := fun c _ => cell_size q f c uniq _ subs
    depleted := by
      intro c active inner
      apply eq_empty_iff_forall_notMem.2
      intro y hy
      obtain ⟨bad, fy⟩ := mem_fiber.1 hy
      obtain ⟨surface, noMark⟩ := (H.mem_supportBad).1 bad
      exact noMark (H.middle_marked_next i out bounds kept
        (outside_edges_middle mono (names ▸ active) inner fy)
        ((H.mem_supportSurface).1 surface).1)
    survive := by
      intro c active inner
      have native := (H.packing i).cell_survivors (H.path i) (H.bst i.castSucc) (H.present i) bounds out f mono q U pre post names active inner
      simpa only [supportSurface, kept] using native
    single_pay := by
      intro c _ none some
      obtain ⟨⟨y, r⟩, inCell, mode⟩ := List.countP_pos_iff.1
        (show 0 < singleCount (cell f q c) from Nat.pos_of_ne_zero some)
      have er : r = .single := by simpa using mode
      subst r
      obtain ⟨atRow, fc⟩ := mem_colored.1 inCell
      have sk := mem_singleKeys.2 atRow
      have live := subs y ((single_sublist q).subset sk)
      have good : H.markedAt i.castSucc lo hi y := by
        by_contra noMark
        have bad : y ∈ fiber f c (H.supportBad U i.castSucc lo hi) :=
          mem_fiber.2 ⟨(H.mem_supportBad).2 ⟨live, noMark⟩, fc⟩
        have empty := card_eq_zero.1 none
        rw [empty] at bad
        simp at bad
      exact mem_image.2 ⟨y, mem_filter.2 ⟨List.mem_toFinset.2 sk, good⟩, fc⟩ }
  have cover : colors f (contacts q) ⊆ U.image f := by
    intro c cm
    obtain ⟨y, seen, eq⟩ := mem_image.1 cm
    exact mem_image.2 ⟨y, ((H.mem_supportSurface).1
      (subs y (List.mem_toFinset.1 seen))).2, eq⟩
  have total := D.total _ cover
  have endsPrice : (endpointSet xs).card ≤ 2 * H.positive i lo hi := by
    have ends := endpoints_le xs
    have price : (if xs = [] then 0 else 2) = 2 * H.positive i lo hi := by
      change (if xs = [] then 0 else 2) = 2 * (if xs = [] then 0 else 1)
      split <;> rfl
    rwa [←price]
  change (colors f (contacts q)).card + H.colorReserve f U i.succ lo hi ≤
    H.colorReserve f U i.castSucc lo hi +
      2 * ((endpointSet xs).card + G.card + (endpointSet xs).card) +
        (if contacts q = [] then 0 else 1) at total
  rw [names] at total
  change _ ≤ _ + _ + H.positive i lo hi at total
  change (colors f xs).card + _ ≤ _
  omega

theorem scaled_color_reserve {lo hi : Nat} (f : Nat → Nat) (U : Finset Nat)
    (s : Fin (n + 1)) (K : Nat) (positive : 0 < K) :
    K * H.colorReserve f U s lo hi ≤ 4 * U.card +
      4 * K * (U.image f).card * (1 + Nat.clog 2 K) := by
  have surface : H.supportSurface U s lo hi ⊆ U := inter_subset_right
  have bad : H.supportBad U s lo hi ⊆ U := (filter_subset _ _).trans surface
  have first := scaled_sum f U (U.image f) (H.supportSurface U s lo hi) surface K positive
  have second := scaled_sum f U (U.image f) (H.supportBad U s lo hi) bad K positive
  unfold colorReserve holding
  rw [sum_add_distrib]
  calc
    _ = 2 * (K * (∑ c ∈ U.image f, credit (fiber f c (H.supportSurface U s lo hi)).card)) +
        2 * (K * (∑ c ∈ U.image f, credit (fiber f c (H.supportBad U s lo hi)).card)) := by ring
    _ ≤ 4 * (U.card + (U.image f).card * (K * (1 + Nat.clog 2 K))) := by omega
    _ = _ := by ring

theorem color_span {lo hi : Nat} (bounds : lo ≤ hi) (a b : Fin (n + 1)) (period : a ≤ b)
    (out : ∀ i ∈ during a b, H.query i < lo ∨ hi < H.query i)
    (kept : ∀ i ∈ during a b, H.KeepsBand i lo hi)
    (f : Nat → Nat) (mono : Monotone f) (U : Finset Nat)
    (sample : ∀ i ∈ during a b, ∀ y ∈ H.rowHits i lo hi, y ∈ U)
    (K : Nat) (positive : 0 < K) :
    K * (∑ i ∈ during a b, (colors f (H.rowHits i lo hi)).card) ≤
      K * (15 * (∑ i ∈ during a b, H.positive i lo hi) +
        2 * (∑ i ∈ during a b, H.singleFee i lo hi)) + 4 * U.card +
        4 * K * (U.image f).card * (1 + Nat.clog 2 K) := by
  have start := H.scaled_color_reserve (lo := lo) (hi := hi) f U a K positive
  have raw := time_telescope (fun i => (colors f (H.rowHits i lo hi)).card)
    (fun i => 15 * H.positive i lo hi + 2 * H.singleFee i lo hi) (fun s => H.colorReserve f U s lo hi) a b period
    (fun i im => by simpa only [Nat.add_assoc] using H.color_row bounds f mono U i (out i im) (kept i im) (sample i im))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at raw
  have coarse : (∑ i ∈ during a b, (colors f (H.rowHits i lo hi)).card) ≤
      H.colorReserve f U a lo hi + (15 * (∑ i ∈ during a b, H.positive i lo hi) +
        2 * (∑ i ∈ during a b, H.singleFee i lo hi)) := by omega
  have scaled := Nat.mul_le_mul_left K coarse
  rw [Nat.mul_add] at scaled
  omega

end BranchTrace
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.BranchTrace.color_row
#print axioms SplaySplit.Perturbed.BranchTrace.color_span
