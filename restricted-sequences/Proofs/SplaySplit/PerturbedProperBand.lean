import SplaySplit.PerturbedArmReserve
import SplaySplit.PerturbedSweepQuery
import SplayLaminar.PacketWord

/-! A proper interval phase on a true destructive split branch. The
lower cutoff advances on an own source. Exterior left rows are idle;
other exterior rows preserve the cutoff. The selected daughter retains
the surviving interval with its exact physical shape. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.Arm SplayLaminar.Arm.Capped SplaySplit.Perturbed.Packet
open SplayLaminar.Packet (phaseDate phase_ends)
noncomputable section
attribute [local instance] Classical.propDecidable

structure ProperBand {n : Nat} (H : BranchTrace n) (lo : Fin (n + 1) → Nat)
    (hi : Nat) (a b : Fin (n + 1)) : Prop where
  ordered : a ≤ b
  bounds : ∀ i ∈ during a b, lo i.castSucc ≤ hi
  left_idle : ∀ i ∈ during a b, H.query i < lo i.castSucc → H.rowHits i (lo i.castSucc) hi = []
  outside : ∀ i ∈ during a b, (H.query i < lo i.castSucc ∨ hi < H.query i) →
    lo i.succ = lo i.castSucc
  inside : ∀ i ∈ during a b, lo i.castSucc ≤ H.query i → H.query i ≤ hi →
    lo i.succ = H.query i + 1
  retained : ∀ i ∈ during a b, H.KeepsBand i (lo i.succ) hi

namespace ProperBand
variable {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} (P : ProperBand H lo hi a b)

include P in
theorem own_match (i : Fin n) (im : i ∈ during a b)
    (lower : lo i.castSucc ≤ H.query i) (upper : H.query i ≤ hi) :
    lo i.succ = H.query i + 1 ∧ ∃ m : NearMatch,
      m.before = clip (H.query i) hi (H.tree i.castSucc) ∧
      m.after = clip (H.query i + 1) hi (H.tree i.succ) := by
  have advance := P.inside i im lower upper
  obtain ⟨m, before, after_, _, _⟩ := (H.packing i).actual_near (H.path i)
    (H.bst i.castSucc) (H.present i) upper
  have kept := P.retained i im
  rw [advance] at kept
  exact ⟨advance, m, before, after_.trans kept.symm⟩

include P in
/-- The far-row price has a tunable raw-volume coefficient 2/(K+1).
The only additional term counts actual extra-single keys in the band. -/
theorem far_tariff (f : Nat → Nat) (mono : Monotone f) (C : Finset Nat) (K : Nat)
    (cover : ∀ i ∈ during a b, hi < H.query i → ∀ y ∈ H.rowHits i (lo i.castSucc) hi, f y ∈ C) :
    (K + 1) * (∑ i ∈ during a b, if hi < H.query i then
      (colors f (H.rowHits i (lo i.castSucc) hi)).card else 0) ≤
      (K + 1) * (3 * (C.card * K)) +
      ∑ i ∈ during a b, if hi < H.query i then
        (K + 1) * (7 * H.positive i (lo i.castSucc) hi + H.singleFee i (lo i.castSucc) hi) +
          2 * (H.rowHits i (lo i.castSucc) hi).length
        else if lo i.castSucc ≤ H.query i then (K + 1) * 5 else 0 := by
  let hold := fun s => (K + 1) * H.reserve f C K s (lo s) hi
  let work := fun i => if hi < H.query i then
    price f K (farSet (clip (lo i.castSucc) hi (H.tree i.castSucc)))
      (H.rowHits i (lo i.castSucc) hi) else 0
  let charge := fun i => if hi < H.query i then
      (K + 1) * (7 * H.positive i (lo i.castSucc) hi + H.singleFee i (lo i.castSucc) hi) +
        2 * (H.rowHits i (lo i.castSucc) hi).length
    else if lo i.castSucc ≤ H.query i then (K + 1) * 5 else 0
  have step (i : Fin n) (im : i ∈ during a b) :
      (K + 1) * work i + hold i.succ ≤ hold i.castSucc + charge i := by
    dsimp only [work, hold, charge]
    by_cases right : hi < H.query i
    · have fixed := P.outside i im (.inr right)
      have kept := P.retained i im
      rw [fixed] at kept
      simp only [ite_eq_left right, fixed]
      have bill := H.far_row f mono C K (P.bounds i im) i right kept (cover i im right)
      simpa only [Nat.mul_add, Nat.add_assoc] using bill
    · simp only [ite_eq_right right, Nat.mul_zero, Nat.zero_add]
      by_cases low : H.query i < lo i.castSucc
      · have fixed := P.outside i im (.inl low)
        have kept := P.retained i im
        rw [fixed] at kept
        simp only [ite_eq_right low.not_ge, Nat.add_zero, fixed]
        exact Nat.mul_le_mul_left _ (H.quiet f C K (P.bounds i im) i (.inl low) kept (P.left_idle i im low))
      · obtain ⟨advance, m, before, after_⟩ := P.own_match i im (Nat.le_of_not_gt low) (Nat.le_of_not_gt right)
        simp only [ite_eq_left (Nat.le_of_not_gt low), advance, ←Nat.mul_add]
        exact Nat.mul_le_mul_left _ (H.own f C K i (Nat.le_of_not_gt low)
          (Nat.le_of_not_gt right) m before after_)
  have total := time_telescope (fun i => (K + 1) * work i) charge hold a b P.ordered step
  have initial : hold a ≤ (K + 1) * (3 * (C.card * K)) :=
    Nat.mul_le_mul_left _ (H.reserve_start f C K a (lo a) hi)
  have scalar : (K + 1) * (∑ i ∈ during a b, work i) ≤
      (K + 1) * (3 * (C.card * K)) + ∑ i ∈ during a b, charge i := by
    rw [Finset.mul_sum]
    omega
  apply le_trans _ scalar
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro i _
  by_cases right : hi < H.query i
  · simp only [work, ite_eq_left right]
    exact boolean_le_price f K _ _
  · simp [work, right]

private theorem transport_row {hi l u l' u' : Nat}
    {s t s' t' : DequeSplay.Tree} {original : BinaryTree Nat}
    {x : Nat} {packing : Packing Nat} {p q : Prop} (hl : l = l') (hu : u = u') (hs : s = s')
    (ht : t = t') (hp : p = q)
    (old : ∃ r : SweepRow hi l u s t, r.Original original x packing p) :
    ∃ r : SweepRow hi l' u' s' t', r.Original original x packing q := by
  subst_vars
  exact old

include P in
/-- The existing abstract colored sweep receives true split states,
native pairings, exact exterior contacts, and original chronological dates. -/
theorem extract : ∃ S : Sweep n hi,
    (∀ i, S.cut i = lo (phaseDate a b i)) ∧
    (∀ i, S.state i = clip (S.cut i) hi (H.tree (phaseDate a b i))) ∧
    ∀ i, (S.step i).Original (H.tree i.castSucc) (H.query i) (H.packing i) (i ∈ during a b) := by
  let c := fun i => lo (phaseDate a b i)
  let s := fun i => clip (c i) hi (H.tree (phaseDate a b i))
  have all (i : Fin n) : ∃ r : SweepRow hi (c i.castSucc) (c i.succ) (s i.castSucc) (s i.succ),
      r.Original (H.tree i.castSucc) (H.query i) (H.packing i) (i ∈ during a b) := by
    by_cases active : i ∈ during a b
    · obtain ⟨first, last⟩ := (phase_ends P.ordered i).1 active
      obtain ⟨r, facts⟩ := SweepRow.from_query (H.packing i) (H.path i) (H.bst i.castSucc)
        (H.present i) (P.bounds i active) (P.outside i active) (P.inside i active) (P.left_idle i active)
      have kept := P.retained i active
      exact transport_row (show lo i.castSucc = c i.castSucc by simp [c, first])
        (show lo i.succ = c i.succ by simp [c, last])
        (show clip (lo i.castSucc) hi (H.tree i.castSucc) = s i.castSucc by simp [s, c, first])
        (show clip (lo i.succ) hi ((H.packing i).finish (H.tree i.castSucc) (H.query i)) = s i.succ from
          kept.symm.trans (by simp [s, c, last]))
        (propext ⟨fun _ => active, fun _ => True.intro⟩) ⟨r, facts⟩
    · have eq := (phase_ends P.ordered i).2 active
      have row : (SweepRow.idle (c i.castSucc) (s i.castSucc) : SweepRow hi _ _ _ _).Original
          (H.tree i.castSucc) (H.query i) (H.packing i) (i ∈ during a b) := by
        constructor
        · simp [SweepRow.source, SweepRow.ownMatch, active]
        · simp [SweepRow.farVisits, active]
        · simp [SweepRow.lowerAdjacent]
        · simp [SweepRow.ownMatch]
        · simp [SweepRow.extraNames]
      exact transport_row rfl (show c i.castSucc = c i.succ from congrArg lo eq) rfl
        (show s i.castSucc = s i.succ by simp [s, c, eq]) rfl ⟨_, row⟩
  choose step witness using all
  refine ⟨⟨c, s, clip_order _ _ _ (H.bst _), ?_, step⟩, fun _ => rfl, fun _ => rfl, witness⟩
  intro y ym
  exact (clip_range _ _ _ _ ym).1

end ProperBand
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.ProperBand.far_tariff
#print axioms SplaySplit.Perturbed.ProperBand.extract
