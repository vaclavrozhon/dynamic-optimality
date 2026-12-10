import SplayLaminar.MixedRawDaughters
import SplayLaminar.MixedGeometricTrees
import SplayLaminar.MixedLossOrder
import SplayLaminar.LossLabelOrder
import SplayLaminar.LossGroupSites

/-! Each pending loss has a particular original receiving piece. Its two
bounds are the entry times of this piece and its immediate missing subtree. -/
namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset
open SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder (request_in color)
open SplayLaminar.Preorder.Retained (keys_mem own_color)
open SplayLaminar.Preorder.Retained.Geometric (Piece owner all Owns owner_spec owner_eq typed)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {H : Execution}

abbrev roster (s:H.RawLoss) := (layout H).owner s.donor
abbrev destination (s:H.RawLoss) := (layout H).owner s.receipt
abbrev outgoing (s:H.RawLoss) := branch H (roster s) s.name
abbrev receiving (s:H.RawLoss) := branch H (destination s) s.name
abbrev issuingColor (s:H.RawLoss) := color (Preorder.Retained.keys (owner H.input (roster s)).top) s.name
abbrev leftReturn (s:H.RawLoss) := decide (H.word s.receipt < s.name)
abbrev rawGroup (s:H.RawLoss) : Nat×Nat×Bool := (roster s,outgoing s,leftReturn s)

def External (s:H.RawLoss) : Prop := roster s≠destination s ∧ s.name∉(owner H.input (destination s)).top
def extSites (H:Execution) := (univ : Finset H.RawLoss).filter External

theorem external_of_mem {s:H.RawLoss} (sm:s∈extSites H) : External s := (mem_filter.1 sm).2
theorem fresh_at_receipt (s:H.RawLoss) : s.name∈H.freshNames s.receipt.val := (mem_filter.1 s.mem_loss).1

abbrev IsDaughter (i:Fin H.dates) (u y:Nat) :=
  u∈(layout H).roots ∧ (layout H).parent u=(layout H).owner i ∧ y∈(layout H).inside u ∧
    i.val<(layout H).cut u ∧ ((∀z∈(layout H).inside u,H.word i<z) ∨ (∀z∈(layout H).inside u,z<H.word i))

theorem issuing_daughter {s:H.RawLoss} (ex:External s) : IsDaughter s.donor (outgoing s) s.name :=
  (branch_spec H s.donor s.name_at_donor).resolve_left (branch_cross H s ex.1).1

theorem receiving_daughter {s:H.RawLoss} (ex:External s) : IsDaughter s.receipt (receiving s) s.name :=
  (branch_spec H s.receipt (fresh_at_receipt s)).resolve_left ex.2

theorem crossing_entry {s:H.RawLoss} (ex:External s) :
    s.donor.val<(layout H).cut (outgoing s) ∧ (layout H).cut (outgoing s) ≤ s.receipt.val :=
  ⟨(issuing_daughter ex).2.2.2.1,(branch_cross H s ex.1).2.1⟩

theorem return_shore {s:H.RawLoss} (ex:External s) {z:Nat} (zm:z∈(layout H).inside (receiving s)) :
    (leftReturn s=true → H.word s.receipt<z) ∧ (leftReturn s=false → z<H.word s.receipt) := by
  have info:=receiving_daughter ex
  have sy:=info.2.2.1
  rcases info.2.2.2.2 with lt|gt
  · have t : leftReturn s=true := decide_eq_true (lt _ sy)
    exact ⟨fun _ => lt _ zm,fun f => by simp [t] at f⟩
  · have t : leftReturn s=false := decide_eq_false (not_lt_of_gt (gt _ sy))
    exact ⟨fun f => by simp [t] at f,fun _=>gt _ zm⟩

theorem equal_name {s t:H.RawLoss} (sm:s∈extSites H) (tm:t∈extSites H)
    (group:rawGroup s=rawGroup t) (eq:s.name=t.name) : s=t := by
  have a:=crossing_entry (external_of_mem sm)
  have b:=crossing_entry (external_of_mem tm)
  have g:=congrArg (fun z:Nat×Nat×Bool=>z.2.1) group
  change outgoing s=outgoing t at g
  rw [←g] at b
  exact RawLoss.snapshot_injective eq a.1 a.2 b.1 b.2

theorem project_mark {s:H.RawLoss} (sm:s∈extSites H) :
    (layout H).Mark (roster s) (receiving s) := by
  have ex:=external_of_mem sm
  have rr:=receiving_daughter ex
  have cr:=branch_cross H s ex.1
  refine ⟨(trees H).owner_mem s.donor,rr.1,.inr ⟨⟨s.donor,s.receipt,s.name,s.next,s.lost,s.name_fresh,rfl,rr.2.2.1,?_,?_⟩⟩⟩
  · rw [rr.2.1]; exact cr.2.2.2
  · rw [rr.2.1]; exact cr.2.2.1

theorem external_order (H:Execution) :
    SplayLossRuns.NoGroupedAlternation (extSites H) rawGroup RawLoss.name receiving := by
  let P:=layout H
  apply SplayLossRuns.no_grouped_crossing (extSites H) rawGroup RawLoss.name receiving
    (fun s=>s.donor.val) (fun s=>s.receipt.val) (fun s=>H.word s.receipt)
    (fun g=>P.cut g.2.1) (fun u=>P.cut (P.parent u)) P.cut
    (fun u z=>z∈P.inside u) (fun g=>g.2.2)
  · exact fun i im=>crossing_entry (external_of_mem im)
  · intro i im
    have d:=receiving_daughter (external_of_mem im)
    exact ⟨d.2.1 ▸ owner_before H i.receipt,d.2.2.2.1⟩
  · exact fun i im=>(receiving_daughter (external_of_mem im)).2.2.1
  · intro i im j _ k km eq a b
    have I:=receiving_daughter (external_of_mem im)
    have K:=receiving_daughter (external_of_mem km)
    have r:=by_root H I.1
    exact keys_mem.2 (Preorder.whole_convex H.inputBST (typed r.1).whole (keys_mem.1 I.2.2.1)
      (keys_mem.1 (eq ▸ K.2.2.1)) (H.on_input j.receipt.isLt j.next.second) a.le b.le)
  · intro i im j jm ne jI
    have I:=receiving_daughter (external_of_mem im)
    have J:=receiving_daughter (external_of_mem jm)
    exact nested_entries H I.1 J.1 ne jI J.2.2.1
  · exact fun i im _ zm=>return_shore (external_of_mem im) zm
  · intro i _ j _ early later ⟨lo,hi⟩
    exact i.next.sleeping_cone i.lost early later lo.le hi.le j.next.second

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.external_order
