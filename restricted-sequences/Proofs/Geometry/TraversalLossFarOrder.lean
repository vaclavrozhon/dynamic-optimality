import Geometry.TraversalLossReceipt
import Geometry.TraversalLossPiece
import Geometry.TraversalLossProjected
import SplayLaminar.GeometricDestination
import SplayLaminar.LossLabelOrder
import SplayLaminar.LossGroupSites

/-! The ordered spatial table of genuine Greedy transfers between connected
parts of the input tree. All sites are original donor/target/receipt triples. -/
namespace DequeTraversal.Trace
open BinaryTree SplayTree SplayOrdinary SplayLaminar.Preorder SplayTraversal.Physical
open SplayLaminar.Preorder.Retained SplayLaminar.Preorder.Retained.Geometric Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat} {A : Trace n} {H : Execution}

def remote (G : A.StaticSchedule H) : Finset A.Receipt := univ.filter fun s =>
  s.giver G ≠ s.getter G ∧ s.val.2 ∉ (Geometric.owner H.input (s.getter G)).top

namespace Receipt
abbrev facesLeft (s : A.Receipt) := decide (A.src s.val.1 < s.val.2)
abbrev reGroup (G : A.StaticSchedule H) (s : A.Receipt) : Nat×Nat×Bool :=
  (s.giver G,s.nearPort G,s.facesLeft)

theorem far_info (G : A.StaticSchedule H) {s : A.Receipt} (m:s∈remote G) :
    let P:=layout H
    s.farPort G∈P.roots ∧ P.parent (s.farPort G)=s.getter G ∧
    s.val.2∈P.inside (s.farPort G) ∧ s.val.1<P.cut (s.farPort G) ∧
      ((∀z∈P.inside (s.farPort G),A.src s.val.1<z) ∨
       (∀z∈P.inside (s.farPort G),z<A.src s.val.1)) := by
  have x:=(branch_spec_of_member H (s.newDate G) (G.subtree s.gap.2.1)).resolve_left
    (mem_filter.mp m).2.2
  refine ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,?_⟩
  rcases x.2.2.2.2 with l|r
  · exact .inl fun z zm => (G.source (s.newDate G)).trans_lt (l z zm)
  · exact .inr fun z zm => (r z zm).trans_eq (G.source (s.newDate G)).symm

theorem near_info (G : A.StaticSchedule H) {s : A.Receipt} (m:s∈remote G) :
    let P:=layout H
    s.nearPort G∈P.roots ∧ P.parent (s.nearPort G)=s.giver G ∧
    s.val.2∈P.inside (s.nearPort G) ∧ s.donor<P.cut (s.nearPort G) :=
  let data := (branch_spec_of_member H (s.oldDate G) (G.subtree s.gap.1)).resolve_left
    (s.crosses G (mem_filter.mp m).2.1).1
  ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1⟩

theorem far_shore (G : A.StaticSchedule H) {s : A.Receipt} (m:s∈remote G) {z}
    (hz : z∈(layout H).inside (s.farPort G)) :
    (s.facesLeft=true → A.src s.val.1<z) ∧ (s.facesLeft=false → z<A.src s.val.1) := by
  have I:=far_info G m
  rcases I.2.2.2.2 with l|r
  · have f:s.facesLeft=true:=decide_eq_true (l _ I.2.2.1)
    exact ⟨fun _=>l _ hz,fun e=>by simp [f] at e⟩
  · have f:s.facesLeft=false:=decide_eq_false (not_lt_of_gt (r _ I.2.2.1))
    exact ⟨fun e=>by simp [f] at e,fun _=>r _ hz⟩

theorem group_order (G : A.StaticSchedule H) :
    SplayLossRuns.NoGroupedAlternation (remote G) (reGroup G) (fun s=>s.val.2) (farPort G) := by
  let P:=layout H
  apply SplayLossRuns.no_grouped_crossing (remote G) (reGroup G) (fun s=>s.val.2) (farPort G)
    donor (fun s=>s.val.1) (fun s=>A.src s.val.1) (fun g=>P.cut g.2.1)
    (fun u=>P.cut (P.parent u)) P.cut (fun u z=>z∈P.inside u) (fun g=>g.2.2)
  · intro i im
    have d:=i.crosses G (mem_filter.mp im).2.1
    exact ⟨d.2.1,d.2.2.1⟩
  · intro i im
    have d:=far_info G im
    exact ⟨d.2.1 ▸ owner_before H (i.newDate G),d.2.2.2.1⟩
  · intro i im; exact (far_info G im).2.2.1
  · intro i im j _ k km eq ab bc
    have I:=far_info G im
    have K:=far_info G km
    have rr:=by_root H I.1
    have known := (request_branch (H.row_mem (j.newDate G).isLt)).key_mem (G.subtree j.gap.2.1)
    exact keys_mem.2 (whole_convex H.inputBST (typed rr.1).whole (keys_mem.1 I.2.2.1)
      (keys_mem.1 (eq ▸ K.2.2.1)) known ab.le bc.le)
  · intro i im j jm ne jI
    have I:=far_info G im
    have J:=far_info G jm
    exact nested_entries H I.1 J.1 ne jI J.2.2.1
  · exact fun _ im _ hz=>far_shore G im hz
  · intro i _ j _ early later ⟨lo,hi⟩
    exact A.receipt_cone i.gap early.le later lo hi j.gap.2.1

theorem far_mark (G:A.StaticSchedule H) {s:A.Receipt} (m:s∈remote G) :
    A.ArmMark H (s.giver G) (s.farPort G) := by
  have I:=far_info G m
  have C:=s.crosses G (mem_filter.mp m).2.1
  refine ⟨(trees H).owner_mem (s.oldDate G),I.1,.inr ⟨⟨s,rfl,I.2.2.1,?_,?_⟩⟩⟩
  · rw [I.2.1];exact C.2.2.2.1
  · rw [I.2.1];exact C.2.2.2.2

end Receipt
end
end DequeTraversal.Trace
