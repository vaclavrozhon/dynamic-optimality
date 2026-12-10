import SplaySplit.PerturbedPhysical
import SplayLaminar.PacketOwnTape

/-! Exact interval compiler for arbitrary literal one/two-frame packings.
The old NearMatch datatype already supports arbitrary singleton positions.
Here its before-state, after-state and complete role tape are connected
to the actual modified BST, rather than to an ordinary splay after-tree. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed
open SplayLaminar.Packet

namespace Packing

def clipGroups (x hi : Nat) : Packing Nat → List DequeSplay.StaticPath.Group
  | .done => []
  | .zig f p => groupOf (activePiece x hi f) none ++ p.clipGroups x hi
  | .double f g p => groupOf (activePiece x hi f) (activePiece x hi g) ++ p.clipGroups x hi

private theorem wrap_group (a b : Option Piece) (t : DequeSplay.Tree) :
    (groupOf a b).foldl beforeGroup t = wrap b (wrap a t) := by
  cases a <;> cases b <;> rfl

theorem clip_reassemble {x hi : Nat} (p : Packing Nat) (t : BinaryTree Nat)
    (dirs : ∀ f ∈ p.frames, Direction x f) (offs : ∀ f ∈ p.frames, x ∉ f.sibling) :
    clip x hi (reassemble t p.frames) = (p.clipGroups x hi).foldl beforeGroup (clip x hi t) := by
  induction p generalizing t with
  | done => rfl
  | zig f p ih =>
    rw [frames,reassemble_cons,ih _ (fun g gm => dirs g (by simp [frames,gm]))
      (fun g gm => offs g (by simp [frames,gm]))]
    simp only [clipGroups,List.foldl_append,wrap_group,wrap]
    rw [clip_attach f (dirs _ (by simp [frames])) (offs _ (by simp [frames]))]
    rfl
  | double f g p ih =>
    rw [frames,reassemble_cons,reassemble_cons,ih _ (fun j jm => dirs j (by simp [frames,jm]))
      (fun j jm => offs j (by simp [frames,jm]))]
    simp only [clipGroups,List.foldl_append,wrap_group]
    rw [clip_attach g (dirs _ (by simp [frames])) (offs _ (by simp [frames])),
      clip_attach f (dirs _ (by simp [frames])) (offs _ (by simp [frames]))]

theorem search_cascade {x hi : Nat} (p : Packing Nat)
    (dirs : ∀ f ∈ p.frames, Direction x f) (order : p.frames.Pairwise LeftOrder)
    (l r : BinaryTree Nat) :
    clip (x+1) hi (p.run (.node x l r)) =
      (p.clipGroups x hi).foldl afterGroup (clip (x+1) hi r) := by
  induction p generalizing l r with
  | done => simp [run,clipGroups,clip]
  | zig f p ih =>
    obtain ⟨a,b,eq,out⟩ := projected_zig (x := x) (hi := hi) f (dirs _ (by simp [frames])) l r
    change splayUp (.node x l r) [f] = .node x a b at eq
    rw [run,eq,ih (fun j jm => dirs j (by simp [frames,jm])) (List.pairwise_cons.mp order).2]
    simp only [clipGroups,List.foldl_append,out]
  | double f g p ih =>
    have ord := List.pairwise_cons.mp order
    obtain ⟨a,b,eq,out⟩ := projected_pair (x := x) (hi := hi) f g
      (dirs _ (by simp [frames])) (dirs _ (by simp [frames])) (ord.1 _ (by simp)) l r
    change splayUp (.node x l r) [f,g] = .node x a b at eq
    rw [run,eq,ih (fun j jm => dirs j (by simp [frames,jm])) (List.pairwise_cons.mp ord.2).2]
    simp only [clipGroups,List.foldl_append,out]

def groupTags : DequeSplay.StaticPath.Group → Slice
  | .single a => [(a.key,.single)]
  | .double a b => [(b.key,.lose),(a.key,.win)]

private theorem folded (gs : List DequeSplay.StaticPath.Group) (m : NearMatch) :
    ownTape (gs.foldl extend m) = gs.reverse.flatMap groupTags ++ ownTape m := by
  induction gs generalizing m with
  | nil => rfl
  | cons a gs ih =>
    rw [List.foldl_cons,ih]
    cases a <;> simp [groupTags,ownTape,extend,List.append_assoc]

private theorem raw_group (a b : Option Piece) :
    (groupOf a b).reverse.flatMap groupTags = taggedPair (a.map Piece.key) (b.map Piece.key) := by
  cases a <;> cases b <;> rfl

private theorem raw_sel (x hi : Nat) (f : Frame Nat) :
    (activePiece x hi f).map Piece.key = select (x+1) hi f.key := by
  by_cases yes : x < f.key ∧ f.key ≤ hi
  · have yes' : x+1 ≤ f.key ∧ f.key ≤ hi := by omega
    simp [activePiece,select,yes,yes']
  · simp [activePiece,select,yes]

theorem raw_tags (x hi : Nat) (p : Packing Nat) :
    (p.clipGroups x hi).reverse.flatMap groupTags = p.tape (x+1) hi := by
  induction p with
  | done => rfl
  | zig f p ih => simp [clipGroups,tape,raw_group,raw_sel,ih]
  | double f g p ih => simp [clipGroups,tape,raw_group,raw_sel,ih]

/-- The genuine interval NearMatch for the modified physical execution.
No ordinary-state comparison or altered mate partition is assumed. -/
theorem actual_near {x hi : Nat} {T : BinaryTree Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST)
    (has : x ∈ T) (xh : x ≤ hi) :
    ∃ m : NearMatch, m.before = clip x hi T ∧
      m.after = clip (x+1) hi (p.finish T x) ∧ m.sourceName = x ∧
      ownTape m = p.tape (x+1) hi := by
  obtain ⟨l,r,found⟩ := descend_contains' T x bst has
  let D := search_facts x T bst
  have atX := descend_bst x T bst
  rw [found] at atX
  let gs := p.clipGroups x hi
  let init := NearMatch.source x (clip (x+1) hi r)
  have dirs : ∀ f ∈ p.frames, Direction x f := path ▸ D.dirs
  have offs : ∀ f ∈ p.frames, x ∉ f.sibling := path ▸ D.offpath
  have order : p.frames.Pairwise LeftOrder := path ▸ D.increasing
  refine ⟨gs.foldl extend init,?_,?_,packed_source gs init,?_⟩
  · have re := descend_preserves_tree T x
    rw [found,←path] at re
    rw [packed_before,←re,p.clip_reassemble (.node x l r) dirs offs]
    have left := clip_empty_below x hi l (fun k h => lt_of_IsBST_left _ _ _ atX h)
    have right : x ∉ r := fun h => (Nat.lt_irrefl x) (gt_of_IsBST_right _ _ _ atX h)
    simp [gs,init,NearMatch.before,clip,xh.not_gt,left,clip_skip r right]
  · rw [finish,found,p.search_cascade dirs order,packed_after]
    rfl
  · rw [folded]
    simpa [init,gs,ownTape] using p.raw_tags x hi

end Packing
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.clip_reassemble
#print axioms SplaySplit.Perturbed.Packing.search_cascade
#print axioms SplaySplit.Perturbed.Packing.raw_tags
#print axioms SplaySplit.Perturbed.Packing.actual_near
