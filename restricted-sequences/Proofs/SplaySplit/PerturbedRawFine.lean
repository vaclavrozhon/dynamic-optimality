import SplaySplit.PerturbedRawBrackets
import SplayLaminar.LossImageBill

/-! Actual fine ports. A port is a source key together with one color
visited on that source's physical row. Sources occur exactly once, so
this is an honest row/color bill without any ordinary-access footprint. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
open SplayLaminar.Preorder.Retained.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
namespace RawCalendar

def rowPorts (R : Finset Nat) : List Row → Finset (Nat × Nat)
  | [] => ∅
  | row :: rest => ((row.hits.image (color R)).image (fun c => (row.source, c))) ∪ rowPorts R rest

theorem rowPorts_card (R : Finset Nat) (rows : List Row) :
    (rowPorts R rows).card ≤ (rows.map (fun row => (row.hits.image (color R)).card)).sum := by
  induction rows with
  | nil => simp [rowPorts]
  | cons row rest ih =>
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le ih)

theorem row_port {R : Finset Nat} {rows : List Row} {row : Row}
    (member : row ∈ rows) {y : Nat} (hit : y ∈ row.hits) :
    (row.source, color R y) ∈ rowPorts R rows := by
  induction rows with
  | nil => exact (List.not_mem_nil member).elim
  | cons head rest ih =>
    rcases List.mem_cons.1 member with same | later
    · subst head
      exact mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _ hit))
    · exact mem_union_right _ (ih later)

variable {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)

include bst in
theorem source_date_injective {i j : Fin plan.rows.length}
    (same : (plan.rows.get i).source = (plan.rows.get j).source) : i = j := by
  let cast (k : Fin plan.rows.length) : Fin (plan.rows.map Row.source).length :=
    ⟨k.val, by simpa only [List.length_map] using k.isLt⟩
  have equal : (plan.rows.map Row.source).get (cast i) =
      (plan.rows.map Row.source).get (cast j) := by
    simpa only [List.get_eq_getElem, List.getElem_map] using same
  have values : (cast i).val = (cast j).val := congrArg
    (fun k : Fin (plan.rows.map Row.source).length => k.val)
      ((plan.sources_nodup bst).injective_get equal)
  exact Fin.ext values

def finePorts (p : Piece) := rowPorts (keys p.top) (plan.retainedRows (keys p.top))

theorem finePorts_card (p : Piece) : (finePorts plan p).card ≤ plan.retainedFine (keys p.top) :=
  rowPorts_card _ _

def portUnion : List Piece → Finset (Nat × Nat)
  | [] => ∅
  | p :: ps => finePorts plan p ∪ portUnion ps

theorem portUnion_card (ps : List Piece) :
    (portUnion plan ps).card ≤ (ps.map (fun p => plan.retainedFine (keys p.top))).sum := by
  induction ps with
  | nil => simp [portUnion]
  | cons p ps ih => exact (card_union_le _ _).trans (Nat.add_le_add (finePorts_card plan p) ih)

theorem in_portUnion {p : Piece} {ps : List Piece} (member : p ∈ ps)
    {port : Nat × Nat} (paid : port ∈ finePorts plan p) : port ∈ portUnion plan ps := by
  induction ps with
  | nil => exact (List.not_mem_nil member).elim
  | cons head rest ih =>
    rcases List.mem_cons.1 member with rfl | later
    · exact mem_union_left _ paid
    · exact mem_union_right _ (ih later)

theorem physical_port {i : Fin plan.rows.length} {y : Nat} (hit : y ∈ (plan.rows.get i).hits) :
    ((plan.rows.get i).source, color (keys (owner plan.queryTree ((plan.calendar bst).owner i)).top) y)
      ∈ portUnion plan (all plan.queryTree) := by
  let H := plan.skeleton bst
  let p := owner plan.queryTree (plan.rows.get i).source
  have owns : Owns plan.queryTree p (plan.rows.get i).source :=
    owner_spec (plan.query_bst bst) (plan.source_in_query bst (List.get_mem _ _))
  have name : (plan.calendar bst).owner i = p.name := by
    change (owner plan.queryTree (H.word (plan.skeletonDate bst i))).name = p.name
    rw [plan.static_word bst i]
  have representative : owner plan.queryTree ((plan.calendar bst).owner i) = p := by
    rw [name]
    exact rep_named H owns.1
  rw [representative]
  apply in_portUnion plan (p := p) owns.1
  apply row_port (row := plan.rows.get i) _ hit
  exact List.mem_filter.2 ⟨List.get_mem _ _, decide_eq_true (keys_mem.2 owns.2)⟩

def fineBill (s : LossSite plan.rows.get) :=
  (((plan.rows.get s.donor).source, issuingColor plan bst s), leftReturn plan s)

def signedPorts := portUnion plan (all plan.queryTree) ×ˢ (univ : Finset Bool)

theorem paid_port (s : LossSite plan.rows.get) : fineBill plan bst s ∈ signedPorts plan :=
  mem_product.2 ⟨physical_port plan bst s.contact.first, mem_univ _⟩

theorem signedPorts_card : (signedPorts plan).card ≤ 2 * plan.geometricFine := by
  unfold signedPorts
  rw [card_product, show (univ : Finset Bool).card = 2 by decide, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (portUnion_card plan _)

theorem external_rows :
    ((extSites plan bst).image (fun s => (rawGroup plan bst s, s.donor.val))).card ≤
      2 * plan.geometricFine := by
  apply le_trans _ (signedPorts_card plan)
  apply SplayLossRuns.image_bill (extSites plan bst) _ (fineBill plan bst) _
    (fun s _ => paid_port plan bst s)
  intro s sm t tm bill
  have donor : s.donor = t.donor := source_date_injective plan bst
    (congrArg (fun port : (Nat × Nat) × Bool => port.1.1) bill)
  have own : roster plan bst s = roster plan bst t := congrArg (plan.calendar bst).owner donor
  have palette := congrArg (fun port : (Nat × Nat) × Bool => port.1.2) bill
  change color (keys (owner plan.queryTree (roster plan bst s)).top) s.target =
    color (keys (owner plan.queryTree (roster plan bst t)).top) t.target at palette
  rw [←own] at palette
  have daughter := (branch_color_of_member (plan.skeleton bst)
    (plan.skeletonDate bst s.donor) (plan.skeletonDate bst t.donor) own
    (donor_member plan bst s) (donor_member plan bst t)
    (branch_cross plan bst s (external_of_mem plan bst sm).1).1
    (branch_cross plan bst t (external_of_mem plan bst tm).1).1).1
      palette
  exact Prod.ext (Prod.ext own (Prod.ext daughter
    (congrArg (fun port : (Nat × Nat) × Bool => port.2) bill))) (congrArg Fin.val donor)

end RawCalendar
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.RawCalendar.physical_port
#print axioms SplaySplit.Perturbed.RawCalendar.external_rows
