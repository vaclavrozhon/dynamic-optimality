import SplaySplit.PerturbedSweepTariff
import SplaySplit.PerturbedSingletonSites

/-! The pure packet census applies to the split sweep. Its only native
exterior exception is the first own row, established by prior split cuts. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.Arm SplayLaminar.Arm.Capped SplayLaminar.Packet
open SplaySplit.Perturbed.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

namespace PhaseSweep
variable {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} {P : ProperBand H lo hi a b} (A : PhaseSweep P)

theorem unselected_single_colors (f : Nat → Nat) (mono : Monotone f)
    (one : A.sweep.Singles f) (Z : Finset Nat) :
    (∑ i, (((A.sweep.step i).selectedSingles
      ((A.sweep.state 0).inorder.toFinset \ A.sweep.selected f)).image
        (A.sweep.fineOrigin f Z)).card) ≤
      3 * (∑ i, (A.sweep.step i).paidOwn) +
        2 * (2 * (palette (A.sweep.state 0) f).card + Z.card + 2) +
        (∑ i, (A.sweep.step i).extraFee) := by
  let S := A.sweep
  let D := (S.state 0).inorder.toFinset \ S.selected f
  let Y := externalNames (S.state 0) f \ S.selected f
  let label := S.fineOrigin f Z
  let ret := fun i : Fin n => (Y.filter (S.step i).retiringSingle).image label
  have ex : Y ⊆ externalNames (S.state 0) f := Finset.sdiff_subset
  have support : (Y.image label).card ≤ 2 * (palette (S.state 0) f).card + Z.card + 2 :=
    protected_packets S.init mono ex Z
  have retWitness (e : Fin n × SplaySplit.Perturbed.Packet.Sweep.Pkt) (em : e ∈ datedSet ret) :
      ∃ y, y ∈ Y ∧ y ∉ S.selected f ∧ e.2 = label y ∧ (S.step e.1).retiringSingle y := by
    obtain ⟨y, ym, eq⟩ := Finset.mem_image.1 ((dated_mem ret e).1 em)
    obtain ⟨inY, paid⟩ := Finset.mem_filter.1 ym
    exact ⟨y, inY, (Finset.mem_sdiff.1 inY).2, eq.symm, paid⟩
  let key := fun e => if yes : e ∈ datedSet ret then Classical.choose (retWitness e yes) else 0
  have price := S.first_release_sites f mono Z (S.selected f) Y ex (datedSet ret) key
    (fun e em => by simpa [key, em, label] using Classical.choose_spec (retWitness e em))
    (fun i _ ym => by by_contra no; exact S.unselected_reset no i ym)
    (fun i m found y p cap diff => S.cross_selected ((S.step i).cross_target f found cap diff))
    (by
      intro i x src p pm y _ px xy eq
      have low := mono px.le
      have high := mono xy.le
      have impossible := one i x src p pm (by omega)
      omega)
  rw [dated_card] at price
  have days : (univ.filter (fun i => (S.step i).source ≠ none)).card =
      ∑ i, (S.step i).paidOwn := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases src : (S.step i).source = none <;>
      simp [src, SplaySplit.Perturbed.Packet.SweepRow.own_eq]
  rw [days] at price
  have outside := A.low_exterior label Y
  have row (i : Fin n) : (((S.step i).selectedSingles D).image label).card ≤
      2 * (S.step i).paidOwn + (((S.step i).lowExterior Y).image label).card + (ret i).card +
        (S.step i).extraFee := by
    let r := S.step i
    have all : r.selectedSingles D ⊆ r.selectedSingles Y := by
      intro y mem
      have yD := r.single_mem mem
      have yo : y ∉ S.selected f := (mem_sdiff.1 yD).2
      have root := r.single_root mem
      have yY : y ∈ Y := mem_sdiff.2 ⟨S.root_external mono one yo root, yo⟩
      exact r.single_restrict mem yY
    have subset : (r.selectedSingles D).image label ⊆
        (((r.tips.image label) ∪ ((r.lowExterior Y).image label)) ∪ ret i) ∪
          r.extraNames.image label := by
      intro z zm
      obtain ⟨y, ym, rfl⟩ := mem_image.1 zm
      have inY := all ym
      rcases r.singleton_class Y inY with tip | low | paid | extra
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem label tip)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem label low)))
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem label (mem_filter.2 ⟨r.single_mem inY, paid⟩)))
      · exact mem_union_right _ (mem_image_of_mem label extra)
    have count := card_le_card subset
    have outer := card_union_le (((r.tips.image label) ∪ ((r.lowExterior Y).image label)) ∪ ret i)
      (r.extraNames.image label)
    have extraCount : (r.extraNames.image label).card ≤ r.extraFee := card_image_le
    have first := card_union_le ((r.tips.image label) ∪ ((r.lowExterior Y).image label)) (ret i)
    have second := card_union_le (r.tips.image label) ((r.lowExterior Y).image label)
    have tips := r.tips_bound
    have images : (r.tips.image label).card ≤ r.tips.card := card_image_le
    change (((r.selectedSingles D).image label).card) ≤
      2 * r.paidOwn + ((r.lowExterior Y).image label).card + (ret i).card + r.extraFee
    omega
  have total := sum_le_sum (s := univ) (fun i _ => row i)
  simp only [sum_add_distrib, ←Finset.mul_sum] at total
  change (∑ i, (((S.step i).selectedSingles D).image label).card) ≤ _
  dsimp only [S] at support price outside total days ⊢
  omega

end PhaseSweep
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.PhaseSweep.unselected_single_colors
