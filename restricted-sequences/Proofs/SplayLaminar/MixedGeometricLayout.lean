import SplayLaminar.MixedProjected
import SplayLaminar.GeometricLayout

/-! Piece membership is measured in the original query tree. Entry and donor
dates are measured on its independently oriented depth-first traversal. -/
namespace SplayLaminar.Mixed.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder (Request request_in request_key request_branch subtree_ordered trans_whole)
open SplayLaminar.Preorder.Retained (Tree keys keys_mem)
open SplayLaminar.Preorder.Retained.Geometric (Piece all owner prevPiece name_in_top
  owner_eq owner_spec name_unique typed name_in_ambient request_whole rootKey
  root_prev Parent parent_spec gap_spec gap_cover threshold
  gaps_disjoint parent_mem column_unique all_cap)
noncomputable section
def keyDate (H:Execution) (x:Nat) := if h:∃t,t<H.dates ∧ (H.row t).key=x then h.choose else 0

theorem date_spec (H:Execution) {x:Nat} (xm:x∈H.input) :
    keyDate H x<H.dates ∧ (H.row (keyDate H x)).key=x := by
  have ex:=H.query_date xm
  simpa [keyDate,ex] using ex.choose_spec

def layout (H:Execution) : LossLayout H where
  roots := (all H.input).toFinset.image Piece.name
  parent := fun u=>(prevPiece H.input (owner H.input u)).name
  cut := keyDate H
  level := fun u=>(owner H.input u).level
  inside := fun u=>Preorder.Retained.keys (owner H.input u).ambient
  owner := fun i=>(owner H.input (H.word i)).name

theorem rep_named (H:Execution) {p:Piece} (pm:p∈all H.input) :
    owner H.input p.name=p := owner_eq H.inputBST ⟨pm,name_in_top pm⟩

theorem in_roots (H:Execution) {p:Piece} (pm:p∈all H.input) : p.name∈(layout H).roots :=
  mem_image.2 ⟨p,List.mem_toFinset.2 pm,rfl⟩

theorem by_root (H:Execution) {u:Nat} (um:u∈(layout H).roots) :
    owner H.input u∈all H.input ∧ (owner H.input u).name=u := by
  obtain ⟨p,pm,rfl⟩:=mem_image.1 um
  have mem:=List.mem_toFinset.1 pm
  rw [rep_named H mem]
  exact ⟨mem,rfl⟩

theorem owner_iff (H:Execution) {p:Piece} (pm:p∈all H.input) (i:Fin H.dates) :
    (layout H).owner i=p.name ↔ H.word i∈p.top := by
  have o:=owner_spec H.inputBST (request_in (H.row_mem i.isLt))
  change (owner H.input (H.word i)).name=p.name ↔ _
  constructor
  · intro eq;exact name_unique H.inputBST o.1 pm eq ▸ o.2
  · intro h;exact congrArg Piece.name (owner_eq H.inputBST ⟨pm,h⟩)

theorem actual_entry (H:Execution) {p:Piece} (pm:p∈all H.input) :
    keyDate H p.name < H.dates ∧ (H.row (keyDate H p.name)).tree=p.ambient := by
  have c:=typed pm
  have inside:=name_in_ambient pm
  obtain ⟨valid,key⟩:=date_spec H (c.whole.key_mem inside)
  refine ⟨valid,?_⟩
  cases e:p.ambient with
  | nil=>exact (not_mem_nil _ (e ▸ inside)).elim
  | node z l r=>
    have key':(H.row (keyDate H p.name)).key=z:=by simpa [Piece.name,rootKey,e] using key
    have req:=request_whole (e ▸ c.whole)
    have eq:=H.toExecution.request_unique (H.row_mem valid) req key'
    exact congrArg Request.tree eq

theorem first_in (H:Execution) {p:Piece} (pm:p∈all H.input) {i:Fin H.dates}
    (inside:H.word i∈p.ambient) : keyDate H p.name ≤ i.val := by
  have h:=actual_entry H pm
  by_contra! earlier
  exact (H.after earlier h.1).1 (h.2 ▸ inside)

theorem live_inside (H:Execution) {p:Piece} (pm:p∈all H.input) {i:Fin H.dates}
    {y:Nat} (yq:y∈p.ambient) (yi:y∈(H.row i.val).tree) (date:keyDate H p.name ≤ i.val) :
    H.word i∈p.ambient := by
  have root:=actual_entry H pm
  rcases date.eq_or_lt with eq|lt
  · rw [←root.2,eq];exact request_key _
  · have nesting:=(H.after lt i.isLt).2 y (root.2 ▸ yq) yi
    exact root.2 ▸ nesting.key_mem (request_key _)

theorem root_entry_zero (H:Execution) {p:Piece} (m:p∈all H.input) (main:p.ambient=H.input) :
    keyDate H p.name=0 := by
  have d:=actual_entry H m
  by_contra nz
  have pos:0<keyDate H p.name:=Nat.pos_of_ne_zero nz
  have first : H.word ⟨0,pos.trans d.1⟩∈p.ambient:=by
    exact (congrArg (fun T:Tree => (H.row 0).key∈T) main).mpr (request_in (H.row_mem (pos.trans d.1)))
  have never:=first_in H m first
  exact nz (Nat.eq_zero_of_le_zero never)

theorem fresh_parent_before (H:Execution) {u:Nat} (um:u∈(layout H).roots)
    {i:Fin H.dates} {y:Nat} (inrow:y∈(H.row i.val).tree) (inU:y∈(layout H).inside u)
    (before:i.val < (layout H).cut u) (different:(layout H).owner i≠(layout H).parent u) :
    i.val < (layout H).cut ((layout H).parent u) := by
  obtain ⟨p,pm,rfl⟩:=mem_image.1 um;have pIn:=List.mem_toFinset.1 pm
  change y∈Preorder.Retained.keys (owner H.input p.name).ambient at inU
  change (layout H).owner i≠(prevPiece H.input (owner H.input p.name)).name at different
  change i.val<keyDate H p.name at before
  change i.val<keyDate H (prevPiece H.input (owner H.input p.name)).name
  rw [rep_named H pIn] at inU different ⊢
  by_cases root:p.ambient=H.input
  · rwa [root_prev root]
  · let q:=prevPiece H.input p
    have qIn:q∈all H.input:=(parent_spec pIn root).1
    have link:Parent q p:=(parent_spec pIn root).2
    have pSub:=gap_spec _ link.2.2
    by_contra! after
    have src:=live_inside H qIn (pSub.1.key_mem (keys_mem.1 inU)) inrow after
    rcases gap_cover (Preorder.Retained.Geometric.threshold q.level) src with owned|⟨G,gm,xg⟩
    · exact different ((owner_iff H qIn i).2 (link.2.1 ▸ owned))
    · have whole:=trans_whole (gap_spec _ gm).1 (typed qIn).whole
      have yg:=(request_branch ((same_requests _ _).mem_iff.mp ((H.subtree_row_mem whole i).2 xg))).key_mem inrow
      have eq:=gaps_disjoint _ (subtree_ordered (typed qIn).whole H.inputBST) gm link.2.2 yg (keys_mem.1 inU)
      exact (Nat.not_le_of_gt before) (first_in H pIn (eq ▸ xg))

theorem geometric_nested (H:Execution) : (layout H).Nested := by
  constructor
  · intro u um
    exact in_roots H (parent_mem (by_root H um).1)
  · intro u um unlike
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um;have pIn:=List.mem_toFinset.1 pm
    change (prevPiece H.input (owner H.input p.name)).name≠p.name at unlike
    rw [rep_named H pIn] at unlike
    have no:p.ambient≠H.input:=fun h=>unlike (congrArg Piece.name (root_prev h))
    have q:=parent_spec pIn no
    change (owner H.input p.name).level < (owner H.input (prevPiece H.input (owner H.input p.name)).name).level
    rw [rep_named H pIn,rep_named H q.1];exact q.2.1
  · intro u um equal
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um;have pIn:=List.mem_toFinset.1 pm
    change (prevPiece H.input (owner H.input p.name)).name=p.name at equal
    rw [rep_named H pIn] at equal
    apply root_entry_zero H pIn
    by_contra no
    have parent:=parent_spec pIn no
    have self:=name_unique H.inputBST parent.1 pIn equal
    have ord:=parent.2.1
    rw [self] at ord
    exact (Nat.lt_irrefl p.level) ord
  · intro u um
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um;have pIn:=List.mem_toFinset.1 pm
    change keyDate H (prevPiece H.input (owner H.input p.name)).name≤keyDate H p.name
    rw [rep_named H pIn]
    by_cases root:p.ambient=H.input
    · rw [root_prev root]
    · have q:=parent_spec pIn root
      have d:=actual_entry H pIn
      apply first_in H q.1 (i:=⟨keyDate H p.name,d.1⟩)
      have inside:(H.row (keyDate H p.name)).key∈p.ambient:=d.2 ▸ request_key _
      exact (gap_spec _ q.2.2.2).1.key_mem inside
  · intro u um
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um;have pIn:=List.mem_toFinset.1 pm
    change Preorder.Retained.keys (owner H.input p.name).ambient⊆Preorder.Retained.keys (owner H.input (prevPiece H.input (owner H.input p.name)).name).ambient
    rw [rep_named H pIn,rep_named H (parent_mem pIn)]
    by_cases root:p.ambient=H.input
    · rw [root_prev root]
    · exact fun _ m=>keys_mem.2 ((gap_spec _ (parent_spec pIn root).2.2.2).1.key_mem (keys_mem.1 m))
  · intro u um i v y next fresh inU before different
    exact fresh_parent_before H um ((H.fresh_iff i.isLt next.first).1
      (fun ⟨d,lt,atY⟩=>fresh ⟨d,lt.trans next.lt,atY⟩)) inU before different


theorem geometric_coordinates (H:Execution) : (layout H).Coordinates := by
  constructor
  · intro u um
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um
    exact (actual_entry H (List.mem_toFinset.1 pm)).1.trans (Nat.lt_succ_self _)
  · intro u um v vm eq
    have p:=by_root H um
    have q:=by_root H vm
    have ue:=date_spec H ((typed p.1).whole.key_mem (p.2 ▸ name_in_ambient p.1))
    have ve:=date_spec H ((typed q.1).whole.key_mem (q.2 ▸ name_in_ambient q.1))
    exact ue.2.symm.trans ((congrArg (fun t=>(H.row t).key) eq).trans ve.2)
  · intro u v y um vm same ym yn
    have a:=by_root H um
    have b:=by_root H vm
    have id:=column_unique _ H.input H.inputBST (all_cap _) a.1 b.1 same (keys_mem.1 ym) (keys_mem.1 yn)
    exact a.2.symm.trans ((congrArg Piece.name id).trans b.2)

#print axioms geometric_nested
#print axioms geometric_coordinates
end
end SplayLaminar.Mixed.Geometric
