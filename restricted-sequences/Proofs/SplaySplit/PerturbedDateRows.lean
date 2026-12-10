import SplaySplit.PerturbedPhysical
import SplayTraversal.DateWalk

/-! A clock-record row invoice for actual source-to-root packings.
The coarse coefficient eight deliberately avoids the parity-specific
terminal bonus in the sharper ordinary Splay invoice. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Physical.Date.Counting Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Packing

def mixed : Packing Nat → Nat
  | .done => 0
  | .zig _ p => p.mixed
  | .double f g p => (if f.dir = g.dir then 0 else 1) + p.mixed

/-- The old date lemma already allows arbitrary skipped positions.
The genuine mixed doubles of this modified plan give one such choice. -/
theorem mixed_pick (p : Packing Nat) :
    Pick (p.frames.map (fun f => decide (f.dir = .R))) p.mixed := by
  induction p with
  | done => exact .nil
  | zig f p ih => exact .skip _ ih
  | double f g p ih =>
    by_cases same : f.dir = g.dir
    · simpa [frames,mixed,same] using Pick.skip (decide (f.dir = .R))
        (Pick.skip (decide (g.dir = .R)) ih)
    · have diff : decide (f.dir = .R) ≠ decide (g.dir = .R) := by
        rcases f with ⟨d,a,u⟩
        rcases g with ⟨e,b,v⟩
        cases d <;> cases e <;> simp_all
      simpa [frames,mixed,same,Nat.add_comm] using Pick.pair diff ih

theorem frame_count (p : Packing Nat) :
    p.frames.length = 2 * p.losses.length + 2 * p.mixed + p.singles.length := by
  induction p with
  | done => rfl
  | zig f p ih => simp [frames,losses,mixed,singles]; omega
  | double f g p ih =>
    by_cases same : f.dir = g.dir <;> simp [frames,losses,mixed,singles,same] <;> omega

theorem singles_le (p : Packing Nat) : p.singles.length ≤ p.extra + 1 := by
  simpa [markedSingles,markedExtra,extra] using p.markedSingles_le (fun _ => true)

theorem row_bill {T : BinaryTree Nat} {h : Date.Height} {x : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (ok : Date.Valid h T) (has : x ∈ T) :
    (visited T x).length ≤ 2 * p.losses.length + 6 * (Date.marks h T x).card + p.extra + 2 := by
  let xs := Date.cells h T x
  have native := visited_native bst has
  have sized : (visited T x).length = p.frames.length + 1 := by simp [native,←path]
  have dates := Date.distinct_dates_le_marks bst (Date.valid_heap ok) has
  have sound : dateSet xs ⊆ ((visited T x).map h).toFinset := by
    intro v vm
    rw [native]
    simpa [xs,Date.cells,dateSet,List.map_map,Function.comp_def] using
      (Or.inr (a := v = h x)
        (by simpa [xs,Date.cells,dateSet,List.map_map,Function.comp_def] using vm) :
        v = h x ∨ v ∈ ((descend T x).2.map (fun f => h f.key)))
  have cap : (dateSet xs).card ≤ (Date.marks h T x).card :=
    (card_le_card sound).trans dates
  have bits : xs.map Prod.snd = (p.frames.map (fun f => decide (f.dir = .R))).reverse := by
    simp [xs,Date.cells,←path,List.map_map,Function.comp_def]
  have picked : Pick (xs.map Prod.snd) p.mixed := bits.symm ▸ p.mixed_pick.rev
  have pairs := pairs_in_dates xs (Date.walk_dates (Date.native_walk h T x) (Date.valid_heap ok))
    (Date.native_plateaus ok x) picked
  have census := p.frame_count
  have singles := p.singles_le
  omega

/-- Losing doubles create new firm keys. Every old firm key that can
disappear is a strict pre-row record; untouched payloads stay frozen. -/
theorem firm_row {h : Date.Height} {T : BinaryTree Nat} {x : Nat} {v : Int}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST)
    (has : x ∈ T) (fresh : Date.Cold h v T) (valid : Date.Valid h T) :
    p.losses.length + (Date.firmKeys h T).card ≤
      (Date.marks h T x).card + (Date.firmKeys (Date.paint h v T x) (p.finish T x)).card := by
  let A := Date.firmKeys h T
  let B := Date.firmKeys (Date.paint h v T x) (p.finish T x)
  let L := p.losses.toFinset
  let seen := (visited T x).toFinset
  have marked : A ∩ seen ⊆ Date.marks h T x := by
    intro y m
    obtain ⟨f,atRow⟩ := mem_inter.1 m
    have old := Date.mem_firmKeys.1 f
    exact mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (Date.firm_present old)),
      Date.firm_strict bst has old (List.mem_toFinset.1 atRow)⟩
  have paid (y : Nat) (ym : y ∈ L) : y ∈ seen ∧ y ∈ B := by
    have lost := List.mem_toFinset.1 ym
    exact ⟨List.mem_toFinset.2 (p.loss_seen path bst has lost),
      Date.mem_firmKeys.2 (p.loser_firm path bst has fresh valid lost)⟩
  have covered : (A \ seen) ∪ L ⊆ B := by
    intro y ym
    rcases mem_union.1 ym with stay | new
    · obtain ⟨f,out⟩ := mem_sdiff.1 stay
      exact Date.mem_firmKeys.2 (p.firm_survives path bst has (Date.mem_firmKeys.1 f)
        (fun hit => out (List.mem_toFinset.2 hit)))
    · exact (paid _ new).2
  have disjoint : Disjoint (A \ seen) L := Finset.disjoint_left.2 (by
    intro y stay new; exact (mem_sdiff.1 stay).2 (paid _ new).1)
  have fits := card_le_card covered
  rw [card_union_of_disjoint disjoint] at fits
  have marksCap := card_le_card marked
  have parts := card_sdiff_add_card_inter A seen
  have count : L.card = p.losses.length := List.toFinset_card_of_nodup (p.losses_nodup path bst has)
  change _ + A.card ≤ _ + B.card
  omega

theorem rotation_row_bill {h : Date.Height} {T : BinaryTree Nat} {x : Nat} {v : Int}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST)
    (has : x ∈ T) (fresh : Date.Cold h v T) (valid : Date.Valid h T) :
    p.frames.length + 2 * (Date.firmKeys h T).card ≤
      8 * (Date.marks h T x).card + p.extra + 1 +
        2 * (Date.firmKeys (Date.paint h v T x) (p.finish T x)).card := by
  have raw := p.row_bill path bst valid has
  have firm := p.firm_row path bst has fresh valid
  have size : (visited T x).length = p.frames.length + 1 := by
    simp [visited_native bst has,←path]
  omega

end Packing
end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.mixed_pick
#print axioms SplaySplit.Perturbed.Packing.frame_count
#print axioms SplaySplit.Perturbed.Packing.row_bill
#print axioms SplaySplit.Perturbed.Packing.firm_row
#print axioms SplaySplit.Perturbed.Packing.rotation_row_bill
