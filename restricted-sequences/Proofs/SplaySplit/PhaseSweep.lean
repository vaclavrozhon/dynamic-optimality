import SplaySplit.ProperBand
import SplayLaminar.PacketWordColors

/-! Meter the existing abstract packet sweep on actual destructive states.
Low partners below a previous own cutoff cannot still belong to the true
component, so the low-exterior census has only its first-row exception. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.Arm SplayLaminar.Arm.Capped SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

structure PhaseSweep {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} (P : ProperBand H lo hi a b) where
  sweep : Sweep n hi
  cuts : ∀ i, sweep.cut i = lo (phaseDate a b i)
  states : ∀ i, sweep.state i = clip (sweep.cut i) hi (H.tree (phaseDate a b i))
  real : ∀ i, (sweep.step i).Original (H.tree i.castSucc) (H.query i) (i ∈ during a b)

theorem ProperBand.phase_exists {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} (P : ProperBand H lo hi a b) : Nonempty (PhaseSweep P) := by
  obtain ⟨S, cuts, states, real⟩ := P.extract
  exact ⟨⟨S, cuts, states, real⟩⟩

namespace PhaseSweep
variable {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} {P : ProperBand H lo hi a b} (A : PhaseSweep P)

theorem source_clock (i : Fin n) (x : Nat) (source : (A.sweep.step i).source = some x) :
    H.query i = x := (SweepRow.original_source (A.real i) source).1

theorem mate_member {i : Fin n} {y q : Nat} (m : (A.sweep.step i).nativeMates y q) :
    q ∈ H.tree i.castSucc := by
  have native := (A.real i).pair y q m
  have ray : q ∈ rayKeys (descend (H.tree i.castSucc) (H.query i)).2 :=
    (native_adj_hits (mates_adj native)).2
  apply visited_mem (q := H.query i)
  rw [visited_native (H.bst i.castSucc) (H.present i)]
  exact List.mem_append_left _ ray

theorem low_exterior {γ : Type*} [DecidableEq γ] (label : Nat → γ) (S : Finset Nat) :
    (∑ i, (((A.sweep.step i).lowExterior S).image label).card) ≤ (S.image label).card := by
  let first := fun i : Fin n => (A.sweep.step i).source ≠ none ∧
    ∀ j : Fin n, j < i → (A.sweep.step j).source = none
  let F := univ.filter first
  have unique : F.card ≤ 1 := card_le_one.2 (by
    intro i im j jm
    obtain ⟨ion, ip⟩ := (mem_filter.1 im).2
    obtain ⟨jon, jp⟩ := (mem_filter.1 jm).2
    rcases lt_trichotomy i j with ij | eq | ji
    · exact False.elim (ion (jp i ij))
    · exact eq
    · exact False.elim (jon (ip j ji)))
  have row (i : Fin n) : (((A.sweep.step i).lowExterior S).image label).card ≤
      if i ∈ F then (S.image label).card else 0 := by
    by_cases atFirst : i ∈ F
    · have sub : (A.sweep.step i).lowExterior S ⊆ S :=
        fun _ m => ((A.sweep.step i).exterior_mate S m).1
      simpa [atFirst] using card_le_card (image_mono label sub)
    · rw [ite_eq_right atFirst]
      have empty : (A.sweep.step i).lowExterior S = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        intro y ym
        obtain ⟨_, x, sx, lx, q, ql, mat⟩ := (A.sweep.step i).exterior_mate S ym
        rcases A.sweep.floor_origin i.castSucc with none | ⟨j, old, ji, src, wall⟩
        · exact atFirst (mem_filter.2 ⟨mem_univ _, fun no => by rw [sx] at no; contradiction, none⟩)
        · have wx := A.source_clock i x sx
          have wj := A.source_clock j old src
          have inCurrent := H.in_component i (A.mate_member mat)
          have earlier : j < i := ji
          have donorBelow : H.query j < H.query i := by omega
          have lower := inCurrent.1 j earlier donorBelow
          omega
      simp [empty]
  have total := sum_le_sum (s := univ) (fun i _ => row i)
  have constant : (∑ i : Fin n, if i ∈ F then (S.image label).card else 0) =
      F.card * (S.image label).card := by
    rw [←Finset.sum_filter]
    simp [F]
  rw [constant] at total
  exact total.trans (by simpa using Nat.mul_le_mul_right (S.image label).card unique)

theorem selected_fees (f : Nat → Nat) (S : Finset Nat)
    (separate : ∀ i x, (A.sweep.step i).source = some x →
      ∀ p ∈ (A.sweep.state 0).inorder, ∀ y ∈ (A.sweep.state 0).inorder,
        p < x → x < y → f p ≠ f y)
    (picked : ∀ i m, (A.sweep.step i).ownMatch = some m →
      ∀ y p, (y, some p) ∈ captured m → f p ≠ f y → p ∈ S) :
    (∑ i, ((A.sweep.step i).selectedSingles S).card) ≤
      3 * (∑ i, (A.sweep.step i).paidOwn) + 4 * S.card +
        ∑ i, (A.sweep.step i).chargedFar f := by
  have invoice := A.sweep.selected_singletons f S separate picked
  have exception := A.low_exterior id S
  simp only [Finset.image_id] at exception
  omega

private theorem sum_during_eq (F : Fin n → Nat) :
    (∑ i ∈ during a b, F i) = ∑ i, if i ∈ during a b then F i else 0 := by
  rw [←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem volume : (∑ i, ((A.sweep.step i).paidOwn + (A.sweep.step i).contactsAt.card)) +
    A.sweep.farVolume ≤ ∑ i ∈ during a b, (H.rowHits i (lo i.castSucc) hi).length := by
  rw [Sweep.farVolume, ←Finset.sum_add_distrib, sum_during_eq]
  apply sum_le_sum
  intro i _
  have used := SweepRow.cash_row (A.real i) (H.bst i.castSucc) (H.present i)
  by_cases im : i ∈ during a b
  · have eq : A.sweep.cut i.castSucc = lo i.castSucc :=
      (A.cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
    simpa [im, eq, BranchTrace.rowHits] using used
  · simpa [im] using used

theorem positives : A.sweep.positives ≤ ∑ i ∈ during a b, H.positive i (lo i.castSucc) hi := by
  rw [Sweep.positives, sum_during_eq]
  apply sum_le_sum
  intro i _
  have used := SweepRow.positive_row (A.real i) (H.bst i.castSucc) (H.present i)
  by_cases im : i ∈ during a b
  · have eq : A.sweep.cut i.castSucc = lo i.castSucc :=
      (A.cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
    by_cases zero : H.rowHits i (lo i.castSucc) hi = []
    · have nil : hitsIn (lo i.castSucc) hi (H.tree i.castSucc) (H.query i) = [] := zero
      simpa [im, eq, BranchTrace.positive, zero, nil] using used
    · have non : hitsIn (lo i.castSucc) hi (H.tree i.castSucc) (H.query i) ≠ [] := zero
      simpa [im, eq, BranchTrace.positive, zero, non] using used
  · simpa [im] using used

theorem word_colors (f : Nat → Nat) (mono : Monotone f) (one : A.sweep.Singles f) :
    (∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card) ≤
      (palette (A.sweep.state 0) f).card +
        (∑ i, ((A.sweep.step i).roots.image f).card) + A.sweep.farCells f := by
  let bill := fun i => ((A.sweep.step i).retiredNames.image f).card +
    ((A.sweep.step i).roots.image f).card + (colors f (A.sweep.step i).farVisits).card
  have row (i : Fin n) (im : i ∈ during a b) :
      (colors f (H.rowHits i (lo i.castSucc) hi)).card ≤ bill i := by
    have clock := ((phase_ends P.ordered i).1 im).1
    have floor : A.sweep.cut i.castSucc = lo i.castSucc := (A.cuts _).trans (congrArg lo clock)
    have tree : A.sweep.state i.castSucc = clip (A.sweep.cut i.castSucc) hi (H.tree i.castSucc) :=
      (A.states i.castSucc).trans (by rw [clock])
    have actual : (A.sweep.step i).Original (H.tree i.castSucc) (H.query i) True := by
      simpa only [im] using A.real i
    have paid := SweepRow.original_colors (H.bst i.castSucc) (H.present i) actual tree
      (fun small => by rw [floor] at small ⊢; exact P.left_idle i im small) f
    simpa only [floor, BranchTrace.rowHits, bill] using paid
  have total : (∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card) ≤ ∑ i, bill i :=
    (sum_le_sum row).trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  simp only [bill, sum_add_distrib] at total
  have retired := A.sweep.retired_colors f mono one
  unfold Sweep.farCells
  omega

end PhaseSweep
end
end SplaySplit
#print axioms SplaySplit.PhaseSweep.low_exterior
#print axioms SplaySplit.PhaseSweep.selected_fees
#print axioms SplaySplit.PhaseSweep.volume
#print axioms SplaySplit.PhaseSweep.word_colors
