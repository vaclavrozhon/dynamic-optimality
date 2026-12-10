import SplayLaminar.MixedGeometricLayout
import SplayLaminar.MixedPieceOrder
import SplayLaminar.GeometricPhysical

namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder (Request request_in request_key)
open SplayLaminar.Preorder.Retained (keys keys_mem)
open SplayLaminar.Preorder.Retained.Geometric (Piece all owner prevPiece typed
  name_in_ambient owner_spec parts_spec all_cap base)
noncomputable section

theorem geometric_order (H:Execution) {u v a b:Nat} (um:u∈(layout H).roots)
    (vm:v∈(layout H).roots) (same:(layout H).level u=(layout H).level v)
    (uv:u<v) (au:a∈(layout H).inside u) (bv:b∈(layout H).inside v) : a<b :=
  Preorder.Retained.Geometric.geometric_order H.toExecution um vm same uv au bv

theorem owner_before (H:Execution) (i:Fin H.dates) : (layout H).cut ((layout H).owner i) ≤ i.val := by
  have this:=owner_spec H.inputBST (request_in (H.row_mem i.isLt))
  exact first_in H this.1 ((typed this.1).kept.retains this.2)

theorem owner_entry (H:Execution) {u:Nat} (um:u∈(layout H).roots) (valid:(layout H).cut u<H.dates) :
    (layout H).owner ⟨(layout H).cut u,valid⟩=u := by
  have oh:=by_root H um
  have e:=date_spec H ((typed oh.1).whole.key_mem (oh.2 ▸ name_in_ambient oh.1))
  change (owner H.input (H.row (keyDate H u)).key).name=u
  rw [e.2,oh.2]

theorem trees (H:Execution) : (layout H).PieceTrees := by
  refine ⟨?_,?_,geometric_order H,?_,?_,owner_before H,fun h=>owner_entry H h _⟩
  · intro u um
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um
    exact (actual_entry H (List.mem_toFinset.1 pm)).1
  · intro u y um yu
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um
    have m:=List.mem_toFinset.1 pm
    change y∈Preorder.Retained.keys (owner H.input p.name).ambient at yu
    rw [rep_named H m] at yu
    change y∈(H.row (keyDate H p.name)).tree
    rw [(actual_entry H m).2];exact keys_mem.1 yu
  · intro u um
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um
    have m:=List.mem_toFinset.1 pm
    exact ⟨p.ambient,p.top,(typed m).whole,(typed m).kept,owner_iff H m⟩
  · intro i
    exact in_roots H (owner_spec H.inputBST (request_in (H.row_mem i.isLt))).1

theorem nested_entries (H:Execution) {u v y:Nat} (um:u∈(layout H).roots) (vm:v∈(layout H).roots)
    (ne:u≠v) (yu:y∈(layout H).inside u) (yv:y∈(layout H).inside v) :
    (layout H).cut u ≤ (layout H).cut ((layout H).parent v) ∨
    (layout H).cut v ≤ (layout H).cut ((layout H).parent u) := by
  have earlier {u v} (um:u∈(layout H).roots) (vm:v∈(layout H).roots) (yu:y∈(layout H).inside u)
      (yv:y∈(layout H).inside v) (old:(layout H).cut u < (layout H).cut v) :
      (layout H).cut u ≤ (layout H).cut ((layout H).parent v) := by
    by_cases eq:u=(layout H).parent v
    · exact (congrArg (layout H).cut eq).le
    · let i:Fin H.dates:=⟨(layout H).cut u,(trees H).entry um⟩
      apply Nat.le_of_lt (fresh_parent_before H vm (i:=i) ((trees H).ambient um yu) yv old ?_)
      rwa [show (layout H).owner i=u from owner_entry H um _]
  have cn:(layout H).cut u≠(layout H).cut v:=fun eq=>ne ((geometric_coordinates H).inject um vm eq)
  rcases lt_or_gt_of_ne cn with lc|rc
  · exact .inl (earlier um vm yu yv lc)
  · exact .inr (earlier vm um yv yu rc)

def levels (H:Execution) := Nat.log base H.input.num_nodes+1

theorem within_levels (H:Execution) {u} (um:u∈(layout H).roots) : (layout H).level u < levels H :=
  Nat.lt_succ_of_le (parts_spec _ _ (all_cap _) (by_root H um).1).2

theorem geometric_density (H:Execution) (j:Nat) :
    1024^j*((layout H).roots.filter (fun u=>(layout H).level u=j)).card ≤ H.dates := by
  rw [H.dates_eq,←SplayTraversal.Public.dates_eq H.toExecution]
  exact Preorder.Retained.Geometric.geometric_density H.toExecution j

end
end SplayLaminar.Mixed.Geometric
#print axioms SplayLaminar.Mixed.Geometric.trees
