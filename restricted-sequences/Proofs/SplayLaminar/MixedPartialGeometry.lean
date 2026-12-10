import SplayLaminar.MixedPartialRawSites
import SplayLaminar.MixedPartialCone
import SplayLaminar.LossLabelOrder

/-! Physical targets remain actual dictionary ranks. Only the geometric
daughters are chosen in the preorder of the requested ranks. -/
namespace SplayLaminar.Mixed.PartialExecution.RawLoss
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Preorder (request_in color color_mono whole_convex)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece all owner_spec owner_eq typed)
open SplayLaminar.Mixed.Geometric
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E:PartialExecution}

abbrev outgoing (s:E.RawLoss) := branch E.skeleton s.roster s.projected
abbrev receiving (s:E.RawLoss) := branch E.skeleton s.destination s.projected
abbrev issuingColor (s:E.RawLoss) := color (Preorder.Retained.keys (SplayLaminar.Preorder.Retained.Geometric.owner E.input s.roster).top) s.projected
abbrev leftReturn (s:E.RawLoss) := decide (E.word s.receipt<s.name)
abbrev rawGroup (s:E.RawLoss) : Nat×Nat×Bool := (s.roster,s.outgoing,s.leftReturn)
abbrev External (s:E.RawLoss) := s.roster≠s.destination ∧ s.projected∉(SplayLaminar.Preorder.Retained.Geometric.owner E.input s.destination).top

theorem external_of_mem {s:E.RawLoss} (mem:s∈E.extSites) : External s := (mem_filter.1 mem).2

theorem donor_cross {s:E.RawLoss} (different:s.roster≠s.destination) :
    s.projected∉(SplayLaminar.Preorder.Retained.Geometric.owner E.input s.roster).top ∧ s.donor.val<(layout E.skeleton).cut s.outgoing ∧
    (layout E.skeleton).cut s.outgoing ≤ s.receipt.val ∧ s.donor.val<(layout E.skeleton).cut s.destination ∧
    (layout E.skeleton).cut s.destination ≤ s.receipt.val :=
  branch_cross_of_rows E.skeleton s.next.lt s.project_at_donor s.project_at_receipt different

abbrev IsDaughter (i:Fin E.dates) (u y:Nat) :=
  u∈(layout E.skeleton).roots ∧ (layout E.skeleton).parent u=(layout E.skeleton).owner i ∧
    y∈(layout E.skeleton).inside u ∧ i.val<(layout E.skeleton).cut u ∧
    ((∀z∈(layout E.skeleton).inside u,E.word i<z) ∨ (∀z∈(layout E.skeleton).inside u,z<E.word i))

theorem issuing_daughter {s:E.RawLoss} (ex:s.External) : IsDaughter s.donor s.outgoing s.projected :=
  (branch_spec_of_member E.skeleton s.donor s.project_at_donor).resolve_left (donor_cross ex.1).1

theorem receiving_daughter {s:E.RawLoss} (ex:s.External) : IsDaughter s.receipt s.receiving s.projected :=
  (branch_spec_of_member E.skeleton s.receipt s.project_at_receipt).resolve_left ex.2

theorem crossing_entry {s:E.RawLoss} (ex:s.External) :
    s.donor.val<(layout E.skeleton).cut s.outgoing ∧ (layout E.skeleton).cut s.outgoing ≤ s.receipt.val :=
  ⟨(donor_cross ex.1).2.1,(donor_cross ex.1).2.2.1⟩

private theorem true_less (pos:0<E.dates) {a b:Nat} (s:E.project pos a<E.project pos b) : a<b :=
  lt_of_not_ge (fun h=>s.not_ge (E.project_mono pos h))

theorem return_shore {s:E.RawLoss} (ex:s.External) {z:Nat}
    (zm:E.project s.positive z∈(layout E.skeleton).inside s.receiving) :
    (s.leftReturn=true → E.word s.receipt<z) ∧ (s.leftReturn=false → z<E.word s.receipt) := by
  have info:=receiving_daughter ex
  have sy:=info.2.2.1
  rcases info.2.2.2.2 with lo|hi
  · have less (x:Nat) (inU:E.project s.positive x∈(layout E.skeleton).inside s.receiving) : E.word s.receipt<x :=
      true_less s.positive ((E.project_fixed s.positive s.receipt).symm ▸ lo _ inU)
    have yes:s.leftReturn=true:=decide_eq_true (less _ sy)
    exact ⟨fun _=>less _ zm,fun bad=>by simp [yes] at bad⟩
  · have less (x:Nat) (inU:E.project s.positive x∈(layout E.skeleton).inside s.receiving) : x<E.word s.receipt :=
      true_less s.positive ((E.project_fixed s.positive s.receipt).symm ▸ hi _ inU)
    have no:s.leftReturn=false:=decide_eq_false (not_lt_of_gt (less _ sy))
    exact ⟨fun bad=>by simp [no] at bad,fun _=>less _ zm⟩

theorem equal_name {s t:E.RawLoss} (sm:s∈E.extSites) (tm:t∈E.extSites)
    (group:s.rawGroup=t.rawGroup) (eq:s.name=t.name) : s=t := by
  have a:=crossing_entry (external_of_mem sm)
  have b:=crossing_entry (external_of_mem tm)
  have g:=congrArg (fun z:Nat×Nat×Bool=>z.2.1) group
  change s.outgoing=t.outgoing at g
  rw [←g] at b
  exact snapshot_injective eq a.1 a.2 b.1 b.2

theorem external_order (E:PartialExecution) (pos:0<E.dates) :
    SplayLossRuns.NoGroupedAlternation E.extSites rawGroup RawLoss.name receiving := by
  let P:=layout E.skeleton
  apply SplayLossRuns.no_grouped_crossing E.extSites rawGroup RawLoss.name receiving
    (fun s=>s.donor.val) (fun s=>s.receipt.val) (fun s=>E.word s.receipt)
    (fun g=>P.cut g.2.1) (fun u=>P.cut (P.parent u)) P.cut
    (fun u z=>E.project pos z∈P.inside u) (fun g=>g.2.2)
  · exact fun i im=>crossing_entry (external_of_mem im)
  · intro i im
    have d:=receiving_daughter (external_of_mem im)
    exact ⟨d.2.1 ▸ owner_before E.skeleton i.receipt,d.2.2.2.1⟩
  · exact fun i im=>(receiving_daughter (external_of_mem im)).2.2.1
  · intro i im j _ k km eq a b
    have I:=receiving_daughter (external_of_mem im)
    have K:=receiving_daughter (external_of_mem km)
    have r:=by_root E.skeleton I.1
    have actual:E.project pos j.name∈E.input:=E.project_mem pos j.name
    exact keys_mem.2 (whole_convex E.inputBST (typed r.1).whole (keys_mem.1 I.2.2.1)
      (keys_mem.1 (eq ▸ K.2.2.1)) actual (E.project_mono pos a.le) (E.project_mono pos b.le))
  · intro i im j jm ne jI
    have I:=receiving_daughter (external_of_mem im)
    have J:=receiving_daughter (external_of_mem jm)
    exact nested_entries E.skeleton I.1 J.1 ne jI J.2.2.1
  · exact fun i im _ zm=>return_shore (external_of_mem im) zm
  · intro i _ j _ early later ⟨lo,hi⟩
    exact i.next.sleeping_cone i.lost early later lo.le hi.le j.next.second

end
end SplayLaminar.Mixed.PartialExecution.RawLoss
#print axioms SplayLaminar.Mixed.PartialExecution.RawLoss.external_order
