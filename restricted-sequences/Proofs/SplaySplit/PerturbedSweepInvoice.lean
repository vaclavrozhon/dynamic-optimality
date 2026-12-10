import SplaySplit.PerturbedSweep
import SplayLaminar.PacketRetirementRun

/-! The selected singleton invoice for the exact-plan sweep.
Every additional unit is an actual extra-single key among the current
interval contacts. Its temporal sum is kept explicit. -/
namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical
open SplayTraversal.Physical.Gap.Block (band band_sum)
open SplayLaminar.Packet (ownTape captured)
open SplayLaminar.Packet.Retirement
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

def selectedSingles (S : Finset Nat) : SweepRow hi l l' t u → Finset Nat
  | .own _ _ _ m .. => S.filter (fun y => (y,Role.single) ∈ ownTape m)
  | _ => ∅

def lowExterior (S : Finset Nat) : SweepRow hi l l' t u → Finset Nat
  | .own _ x T m .. => (S.filter (fun y => (y,Role.single) ∈ ownTape m)).filter
      (fun y => ∃ q, q < l ∧ q < x ∧ Adjacent y q (visited T x))
  | _ => ∅

def paidOwn : SweepRow hi l l' t u → Nat
  | .own .. => 1
  | _ => 0

def chargedFar (f : Nat → Nat) : SweepRow hi l l' t u → Nat
  | .far _ m => resets f none m
  | _ => 0

theorem selected_invoice (r : SweepRow hi l l' t u) (f : Nat → Nat) (S : Finset Nat)
    (separate : ∀ x, r.source = some x → ∀ a ∈ t.inorder, ∀ y ∈ t.inorder,
      a < x → x < y → f a ≠ f y)
    (picked : ∀ m, r.ownMatch = some m → ∀ y a, (y,some a) ∈ captured m → f a ≠ f y → a ∈ S) :
    (r.selectedSingles S).card + mass f S (holders none u) ≤
      3*r.paidOwn + (r.lowExterior S).card + 2*(band S l l').card +
      r.chargedFar f + mass f S (holders none t) + r.extraFee := by
  cases r with
  | idle => simp [selectedSingles,lowExterior,paidOwn,chargedFar,extraFee,extraNames]
  | far m =>
    have price := SplayLaminar.Packet.Retirement.far f S m
    simp only [selectedSingles,lowExterior,paidOwn,chargedFar,extraFee,extraNames,
      Finset.card_empty,Nat.zero_add,Nat.add_zero,Nat.mul_zero]
    omega
  | own x T m bst has lx xh source before native =>
    let E := S.filter (fun y => (y,Role.single) ∈ ownTape m)
    let r := SweepRow.own l x T m bst has lx xh source before native
    have clipMem (y : Nat) (ym : y ∈ T) (low : l ≤ y) (high : y ≤ hi) :
        y ∈ (clip l hi T).inorder := by
      rw [clip_filter _ bst]
      exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 ym,decide_eq_true ⟨low,high⟩⟩
    have price := native.plan.own_single_budget native.path bst has lx f S E (by
      intro y ym
      obtain ⟨sel,hit⟩ := mem_filter.mp ym
      exact ⟨sel,native.tape ▸ hit⟩) (by
      intro a am y ym la ax xy yh
      have id : r.source = some x := by simp [r,SweepRow.source,ownMatch,source]
      exact separate x id a (clipMem _ am la (ax.le.trans xh))
        y (clipMem _ ym (lx.trans xy.le) yh) ax xy)
    have hold := SplayLaminar.Packet.Retirement.near f S m (picked m rfl)
    rw [before] at hold
    have cap : (S.filter (fun a => l ≤ a ∧ a < x)).card ≤ (band S l (x+1)).card := by
      apply card_le_card
      intro z zm
      obtain ⟨sel,low,high⟩ := mem_filter.1 zm
      exact mem_filter.2 ⟨sel,low,by omega⟩
    have fee : (E.filter (fun y => y ∈ native.plan.extraKeys)).card ≤ r.extraFee := by
      apply card_le_card
      intro y ym
      obtain ⟨inE,paid⟩ := mem_filter.mp ym
      have hit : (y,Role.single) ∈ ownTape m := (mem_filter.mp inE).2
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(y,Role.single),hit,rfl⟩),
        List.mem_toFinset.mpr paid⟩
    change E.card + _ ≤ 3*1 + (E.filter _).card + 2*(band S l (x+1)).card + 0 + _ + r.extraFee
    omega

end SweepRow

namespace Sweep
variable {n hi : Nat}

/-- The temporal estimate has one explicit sum of row-owned extra keys.
The holder and retiring-name stocks are shared over the whole sweep. -/
theorem selected_singletons (H : Sweep n hi) (f : Nat → Nat) (S : Finset Nat)
    (separate : ∀ i x, (H.step i).source = some x → ∀ a ∈ (H.state 0).inorder,
      ∀ y ∈ (H.state 0).inorder, a < x → x < y → f a ≠ f y)
    (picked : ∀ i m, (H.step i).ownMatch = some m →
      ∀ y a, (y,some a) ∈ captured m → f a ≠ f y → a ∈ S) :
    (∑ i, ((H.step i).selectedSingles S).card) ≤
      3*(∑ i, (H.step i).paidOwn) + (∑ i, ((H.step i).lowExterior S).card) +
      3*S.card + (∑ i, (H.step i).chargedFar f) + (∑ i, (H.step i).extraFee) := by
  let M := fun i => mass f S (holders none (H.state i))
  let B := fun i : Fin n => (band S (H.cut i.castSucc) (H.cut i.succ)).card
  have one (i : Fin n) := (H.step i).selected_invoice f S (by
    intro x source a am y ym ax xy
    exact separate i x source a ((H.inventory _ _).1 am).1 y ((H.inventory _ _).1 ym).1 ax xy) (picked i)
  have all := Finset.sum_le_sum (s := univ) (fun i _ => one i)
  simp only [Finset.sum_add_distrib] at all
  rw [←Finset.mul_sum,←Finset.mul_sum] at all
  have tel := (Fin.sum_univ_castSucc M).symm.trans (Fin.sum_univ_succ M)
  have totalB : (∑ i, B i) ≤ S.card := band_sum S H.cut H.floor_mono
  have initial : M 0 ≤ S.card := SplayLaminar.Packet.Retirement.start f S _ H.init
  change (∑ i, ((H.step i).selectedSingles S).card) + (∑ i : Fin n, M i.succ) ≤
    3*(∑ i, (H.step i).paidOwn) + (∑ i, ((H.step i).lowExterior S).card) + 2*(∑ i, B i) +
    (∑ i, (H.step i).chargedFar f) + (∑ i : Fin n, M i.castSucc) + (∑ i, (H.step i).extraFee) at all
  omega

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.SweepRow.selected_invoice
#print axioms SplaySplit.Perturbed.Packet.Sweep.selected_singletons
