import SplaySplit.PerturbedReflection

/-! Exact exterior interval matching for either source side of a real
perturbed path. Before/after trees, contacts and role labels all agree
with that same modified execution; reflection retains the same budget. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler

namespace Packing

private theorem group_tape (cut : Nat) (a b : Option Piece) :
    (groupOf a b).reverse.flatMap (groupTape cut) =
      taggedPair (a.bind (fun p => upperSel cut p.key)) (b.bind (fun p => upperSel cut p.key)) := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => by_cases lb : cut < b.key <;> simp [groupOf,groupTape,upperSel,lb,taggedPair]
  | some a => cases b <;> simp [groupOf,groupTape]

private theorem active_sel {x lo hi : Nat} (out : x < lo) (f : Frame Nat) :
    (activePiece x hi f).bind (fun p => upperSel (lo-1) p.key) = select lo hi f.key := by
  by_cases near : x < f.key ∧ f.key ≤ hi
  · simp only [activePiece,near,upperSel,select]
    by_cases low : lo ≤ f.key <;> simp [low,show (lo-1 < f.key) ↔ lo ≤ f.key by omega]
  · have exclude : ¬(lo ≤ f.key ∧ f.key ≤ hi) := by omega
    simp [activePiece,near,select,exclude]

theorem frame_tape_eq {x lo hi : Nat} (out : x < lo) (p : Packing Nat) :
    (p.clipGroups x hi).reverse.flatMap (groupTape (lo-1)) = p.tape lo hi := by
  induction p with
  | done => rfl
  | zig f p ih => simp [clipGroups,tape,group_tape,active_sel out,ih]
  | double f g p ih => simp [clipGroups,tape,group_tape,active_sel out,ih]

theorem genuine_tape_left {x lo hi : Nat} {T : BinaryTree Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (out : x < lo) (bounds : lo ≤ hi) :
    ∃ m : Matching, m.before = reverseTree (clip lo hi T) ∧
      m.after = reverseTree (clip lo hi (p.finish T x)) ∧
      SplayTraversal.Fringe.tape m = p.tape lo hi ∧ contacts m = hitsIn lo hi T x := by
  obtain ⟨l,r,found⟩ := descend_contains' T x bst has
  let gs := p.clipGroups x hi
  let init := NearMatch.source x (clip (x+1) hi r)
  let q := gs.foldl extend init
  let D := search_facts x T bst
  have atX := descend_bst x T bst
  rw [found] at atX
  have dirs : ∀ f ∈ p.frames, Direction x f := path ▸ D.dirs
  have offs : ∀ f ∈ p.frames, x ∉ f.sibling := path ▸ D.offpath
  have order : p.frames.Pairwise LeftOrder := path ▸ D.increasing
  have xh : x ≤ hi := by omega
  have pre : q.before = clip x hi T := by
    have re := descend_preserves_tree T x
    rw [found,←path] at re
    rw [show q = gs.foldl extend init by rfl,packed_before,←re,
      p.clip_reassemble (.node x l r) dirs offs]
    have left := clip_empty_below x hi l (fun k h => lt_of_IsBST_left _ _ _ atX h)
    have right : x ∉ r := fun h => (Nat.lt_irrefl x) (gt_of_IsBST_right _ _ _ atX h)
    simp [gs,init,NearMatch.before,clip,xh.not_gt,left,clip_skip r right]
  have post : q.after = clip (x+1) hi (p.finish T x) := by
    rw [finish,found,p.search_cascade dirs order,show q = gs.foldl extend init by rfl,packed_after]
    rfl
  have small : q.sourceName ≤ lo-1 := by
    rw [show q = gs.foldl extend init by rfl,packed_source]
    change x ≤ lo-1
    omega
  have ord : q.before.Ordered := pre ▸ clip_order x hi T bst
  obtain ⟨bp,ap,_,_⟩ := q.far_spec (lo-1) id small ord
  obtain ⟨b',a'⟩ := retain_shape (lo-1) q
  refine ⟨retain (lo-1) q,
    b'.trans (bp.trans (pre ▸ cut_view (by omega) (by omega) bounds T)),
    a'.trans (ap.trans (post ▸ cut_view (by omega) (by omega) bounds (p.finish T x))),?_,?_⟩
  · rw [show q = gs.foldl extend init by rfl,packed_tape _ _ _
      (show init.sourceName ≤ lo-1 by change x ≤ lo-1; omega) ord]
    simpa [gs,init,retain,SplayTraversal.Fringe.tape] using p.frame_tape_eq out
  · rw [retain_contacts (lo-1) q small ord,←near_spine,pre,←own_left T bst has (by omega)]
    exact subrange _ out

theorem genuine_tape_right {x lo hi : Nat} {T : BinaryTree Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (out : hi < x) (bounds : lo ≤ hi) :
    ∃ m : Matching, m.before = clip lo hi T ∧ m.after = clip lo hi (p.finish T x) ∧
      SplayTraversal.Fringe.tape m = p.tape lo hi ∧ contacts m = hitsIn lo hi T x := by
  let N := T.toKeyList.sum+x+hi
  have b : ∀ k ∈ T, k ≤ N := by
    intro k hk
    have a : k ≤ T.toKeyList.sum := List.single_le_sum (fun a _ => Nat.zero_le a)
      k (mem_iff_mem_toKeyList.mp hk)
    dsimp [N]; omega
  have bn := b _ has
  have key : N-x ∈ invT N T := by
    rw [mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.mpr ⟨x,List.mem_reverse.mpr (mem_iff_mem_toKeyList.mp has),rfl⟩
  have frames : (p.mirrored N).frames = (descend (invT N T) (N-x)).2 := by
    rw [p.mirrored_frames,inv_descend bn b,path]
  obtain ⟨m,ma,mb,mt,mc⟩ := (p.mirrored N).genuine_tape_left frames (inv_bst bst b) key
    (lo := N-hi) (hi := N-lo) (by omega) (by omega)
  rw [clip_reflect T b (by omega) (by omega)] at ma
  rw [p.mirrored_finish bn b,clip_reflect (p.finish T x) (p.finish_bounded path b)
    (by omega) (by omega)] at mb
  refine ⟨renameMatch (N-·) m,
    (renameMatch_before ..).trans (ma ▸ undo _ _ (clip_bounded T b)),
    (renameMatch_after ..).trans (mb ▸ undo _ _ (clip_bounded (p.finish T x) (p.finish_bounded path b))),
    (rename_tape ..).trans (mt ▸ ?_),
    (rename_contacts ..).trans (mc ▸ inv_hits T bn (by omega) (by omega) b)⟩
  exact p.mirrored_tape (by omega) (by omega) (fun f mem => b _ ((search_facts x T bst).keys _ (path ▸ mem)))

end Packing
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.genuine_tape_left
#print axioms SplaySplit.Perturbed.Packing.genuine_tape_right
