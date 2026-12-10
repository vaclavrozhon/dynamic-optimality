import SplayTraversal.FringeCredits

/-! The matched and unmatched interval positions are obtained from the actual
bottom-up pair partition, before any clipping. No re-pairing is used. -/
namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open BinaryTree SplayTree
open SplayTraversal.Physical (visited visited_mem visited_native)

def taggedPair (a b : Option Nat) : Slice := match a,b with
  | none,none=>[]
  | some x,none | none,some x=>[(x,.single)]
  | some x,some y=>[(y,.lose),(x,.win)]

def select (lo hi k : Nat) := if lo≤k ∧ k≤hi then some k else none

def frameTape (lo hi : Nat) : List (Frame Nat)→Slice
  | []=>[]
  | [f]=>taggedPair (select lo hi f.key) none
  | f::g::fs=>frameTape lo hi fs++taggedPair (select lo hi f.key) (select lo hi g.key)

def upperSel (cut k : Nat) := if cut<k then some k else none

def groupTape (cut : Nat) : StaticPath.Group→Slice
  | .single a=>taggedPair (upperSel cut a.key) none
  | .double a b=>taggedPair (upperSel cut a.key) (upperSel cut b.key)

private theorem inner_order (a : StaticPath.Group) (q : NearMatch) (ord : (extend q a).before.Ordered) :
    q.before.Ordered := by
  cases a with
  | single=>exact (node_bounds ord).1
  | double=>exact (node_bounds (node_bounds ord).1).1

private theorem fold_order (gs : List StaticPath.Group) (q : NearMatch) (ord : (gs.foldl extend q).before.Ordered) :
    q.before.Ordered := by
  induction gs generalizing q with
  | nil=>exact ord
  | cons a gs ih=>exact inner_order a q (ih _ ord)

private theorem no_tape {cut : Nat} (q : NearMatch) (small : ∀z∈q.before.inorder,z≤cut)
    (src : q.sourceName≤cut) (ord : q.before.Ordered) : tape (retain cut q)=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  have name : a.1∈(tape (retain cut q)).map Prod.fst := List.mem_map.mpr ⟨a,ha,rfl⟩
  rw [tape_keys,retain_contacts cut q src ord,←near_spine] at name
  obtain ⟨m,lt⟩:=List.mem_filter.mp name
  have cap:=small _ ((spine_members _).1 _ m)
  simp at lt; omega

private theorem extend_tape (cut : Nat) (a : StaticPath.Group) (q : NearMatch)
    (src : q.sourceName≤cut) (ord : (extend q a).before.Ordered) :
    tape (retain cut (extend q a))=groupTape cut a++tape (retain cut q) := by
  cases a with
  | single a =>
    have ⟨ol,_,all,_⟩:=node_bounds ord
    by_cases low:a.key≤cut
    · have no:=no_tape q (fun y h=>(all _ h).le.trans low) src ol
      simp [extend,retain,low,tape,groupTape,upperSel,low.not_gt,taggedPair,no]
    · simp [extend,retain,low,tape,groupTape,upperSel,Nat.lt_of_not_ge low,taggedPair]
  | double a b =>
    have ⟨inside,_,bl,_⟩:=node_bounds ord
    have ⟨ol,_,al,_⟩:=node_bounds inside
    have ab:a.key<b.key := bl _ (by simp [Tree.inorder])
    by_cases bLow:b.key≤cut
    · have aLow:=ab.le.trans bLow
      have no:=no_tape q (fun y h=>(al _ h).le.trans aLow) src ol
      simp [extend,retain,bLow,tape,groupTape,upperSel,aLow.not_gt,bLow.not_gt,taggedPair,no]
    · by_cases aLow:a.key≤cut
      · have no:=no_tape q (fun y h=>(al _ h).le.trans aLow) src ol
        simp [extend,retain,bLow,aLow,tape,groupTape,upperSel,aLow.not_gt,Nat.lt_of_not_ge bLow,taggedPair,no]
      · simp [extend,retain,bLow,aLow,tape,groupTape,upperSel,Nat.lt_of_not_ge aLow,Nat.lt_of_not_ge bLow,taggedPair]

theorem packed_tape (cut : Nat) (gs : List StaticPath.Group) (q : NearMatch)
    (src : q.sourceName≤cut) (ord : (gs.foldl extend q).before.Ordered) :
    tape (retain cut (gs.foldl extend q))=gs.reverse.flatMap (groupTape cut)++tape (retain cut q) := by
  induction gs generalizing q with
  | nil=>rfl
  | cons a gs ih=>
    have source : (extend q a).sourceName=q.sourceName := by cases a <;> rfl
    rw [List.foldl_cons,ih _ (source ▸ src) ord,extend_tape _ _ _ src (fold_order gs _ ord)]
    simp [List.append_assoc]

private theorem group_tape (cut : Nat) (a b : Option Piece) :
    (groupOf a b).reverse.flatMap (groupTape cut)=taggedPair (a.bind (fun p=>upperSel cut p.key))
      (b.bind (fun p=>upperSel cut p.key)) := by
  cases a with
  | none=>
    cases b with
    | none=>rfl
    | some b=>by_cases lb:cut<b.key <;> simp [groupOf,groupTape,upperSel,lb,taggedPair]
  | some a=>cases b <;> simp [groupOf,groupTape]

private theorem active_sel {x lo hi : Nat} (out : x<lo) (f : Frame Nat) :
    (activePiece x hi f).bind (fun p=>upperSel (lo-1) p.key)=select lo hi f.key := by
  by_cases near:x<f.key ∧ f.key≤hi
  · simp only [activePiece,near,upperSel,select]
    by_cases low:lo≤f.key <;> simp [low,show (lo-1<f.key) ↔ lo≤f.key by omega]
  · have exclude : ¬(lo≤f.key ∧ f.key≤hi) := by omega
    simp [activePiece,near,select,exclude]

theorem frame_tape_eq {x lo hi : Nat} (out : x<lo) (fs : List (Frame Nat)) :
    (groups x hi fs).reverse.flatMap (groupTape (lo-1))=frameTape lo hi fs := by
  induction fs using List.twoStepInduction with
  | nil=>rfl
  | singleton f=>simp [groups,frameTape,group_tape,active_sel out]
  | cons_cons f g fs ih=>simp [groups,frameTape,group_tape,active_sel out,ih]

theorem genuine_tape_left {x lo hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST)
    (has : x∈T) (out : x<lo) (bounds : lo≤hi) :
    ∃m : Matching,m.before=reverseTree (clip lo hi T) ∧
      m.after=reverseTree (clip lo hi (splay T x)) ∧
      tape m=frameTape lo hi (descend T x).2 ∧ contacts m=hitsIn lo hi T x := by
  obtain ⟨l,r,found⟩:=descend_contains' T x bst has
  let fs:=(descend T x).2
  let gs:=groups x hi fs
  let init:=NearMatch.source x (clip (x+1) hi r)
  let q:=gs.foldl extend init
  have D:=search_facts x T bst
  have atX:=descend_bst x T bst
  rw [found] at atX
  have xh:x≤hi:=by omega
  have pre:q.before=clip x hi T := by
    rw [show q=gs.foldl extend init by rfl,packed_before,←descend_preserves_tree T x,found,
      clip_reassemble _ _ D.dirs D.offpath]
    have left:=clip_empty_below x hi l (fun k h=>lt_of_IsBST_left _ _ _ atX h)
    have right:x∉r:=fun h=>(Nat.lt_irrefl x) (gt_of_IsBST_right _ _ _ atX h)
    simp [gs,fs,init,NearMatch.before,clip,xh.not_gt,left,clip_skip r right]
  have post:q.after=clip (x+1) hi (splay T x) := by
    have spl:splay T x=splayUp (.node x l r) fs := by
      unfold splay
      generalize H:descend T x=g at found ⊢
      rcases g with ⟨g,p⟩
      change g=.node x l r at found
      subst g
      change splayUp _ p=splayUp _ (descend T x).2
      rw [H]
    rw [spl,search_cascade fs D.dirs D.increasing,show q=gs.foldl extend init by rfl,packed_after]
    rfl
  have small:q.sourceName≤lo-1 := by rw [show q=gs.foldl extend init by rfl,packed_source]; change x≤lo-1; omega
  have ord:q.before.Ordered := pre ▸ clip_order x hi T bst
  obtain ⟨bp,ap,_,_⟩:=q.far_spec (lo-1) id small ord
  obtain ⟨b',a'⟩:=retain_shape (lo-1) q
  refine ⟨retain (lo-1) q,b'.trans (bp.trans (pre ▸ cut_view (by omega) (by omega) bounds T)),
    a'.trans (ap.trans (post ▸ cut_view (by omega) (by omega) bounds (splay T x))),?_,?_⟩
  · rw [show q=gs.foldl extend init by rfl,packed_tape _ _ _ (show init.sourceName≤lo-1 by change x≤lo-1; omega) ord]
    simpa [gs,fs,init,retain,tape] using frame_tape_eq out fs
  · rw [retain_contacts (lo-1) q small ord,←near_spine,pre,←own_left T bst has (by omega)]
    exact subrange _ out



def renameRole (f : Nat→Nat) (a : Nat×Role) : Nat×Role := (f a.1,a.2)

theorem rename_tape (f : Nat→Nat) (m : Matching) :
    tape (renameMatch f m)=(tape m).map (renameRole f) := by
  induction m <;> simp_all [tape,renameMatch,renameRole]

theorem tagged_map (f : Nat→Nat) (a b : Option Nat) :
    (taggedPair a b).map (renameRole f)=taggedPair (a.map f) (b.map f) := by
  cases a <;> cases b <;> rfl

theorem inv_select {k N lo hi : Nat} (kn : k≤N) (low : lo≤N) (high : hi≤N) :
    (select (N-hi) (N-lo) (N-k)).map (N-·)=select lo hi k := by
  have eq : (N-hi≤N-k ∧ N-k≤N-lo) ↔ (lo≤k ∧ k≤hi) := by omega
  simp only [select,eq]
  by_cases inr : lo≤k ∧ k≤hi <;> simp [inr,show N-(N-k)=k by omega]

theorem inv_tape {N lo hi : Nat} (fs : List (Frame Nat)) (ln : lo≤N) (hn : hi≤N)
    (b : ∀f∈fs,f.key≤N) :
    (frameTape (N-hi) (N-lo) (fs.map (invFrame N))).map (renameRole (N-·))=frameTape lo hi fs := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton f =>
    simp [frameTape,invFrame,tagged_map,inv_select (b f (by simp)) ln hn]
  | cons_cons f g fs ih =>
    have next:=ih (by intro h hm; exact b h (by simp [hm]))
    simp only [List.map_cons,frameTape,List.map_append,tagged_map,next,invFrame,
      inv_select (b f (by simp)) ln hn,inv_select (b g (by simp)) ln hn]

theorem genuine_tape_right {x lo hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST)
    (has : x∈T) (out : hi<x) (bounds : lo≤hi) :
    ∃m : Matching,m.before=clip lo hi T ∧ m.after=clip lo hi (splay T x) ∧
      tape m=frameTape lo hi (descend T x).2 ∧ contacts m=hitsIn lo hi T x := by
  let N:=T.toKeyList.sum+x+hi
  have b : ∀k∈T,k≤N := by
    intro k hk
    have a : k≤T.toKeyList.sum := List.single_le_sum (fun a _=>Nat.zero_le a)
      k (BinaryTree.mem_iff_mem_toKeyList.mp hk)
    dsimp [N]; omega
  have bn:=b _ has
  have key : N-x∈invT N T := by
    rw [BinaryTree.mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.mpr ⟨x,List.mem_reverse.mpr (BinaryTree.mem_iff_mem_toKeyList.mp has),rfl⟩
  obtain ⟨m,ma,mb,mt,mc⟩:=genuine_tape_left (invT N T) (inv_bst bst b) key
    (lo:=N-hi) (hi:=N-lo) (by omega) (by omega)
  rw [clip_reflect T b (by omega) (by omega)] at ma
  rw [inv_splay bn b,clip_reflect (splay T x) (splay_bounded T b x) (by omega) (by omega)] at mb
  rw [inv_descend bn b] at mt
  have frames := search_facts x T bst
  refine ⟨renameMatch (N-·) m,(renameMatch_before ..).trans (ma ▸ undo _ _ (clip_bounded T b)),
    (renameMatch_after ..).trans (mb ▸ undo _ _ (clip_bounded (splay T x) (splay_bounded T b x))),
    (rename_tape ..).trans (mt ▸ ?_),
    (rename_contacts ..).trans (mc ▸ inv_hits T bn (by omega) (by omega) b)⟩
  exact inv_tape _ (by omega) (by omega) (fun f mem=>b _ (frames.keys _ mem))

#print axioms genuine_tape_left
#print axioms genuine_tape_right
end SplayTraversal.Fringe
