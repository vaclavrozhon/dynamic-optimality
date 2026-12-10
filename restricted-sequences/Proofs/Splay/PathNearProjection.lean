import Splay.PathFrameSearch

/-! Exact active-interval transition of a successful left-endpoint SEARCH in the
original static dictionary. No deletion is performed in the search tree. -/
namespace DequeSplay.StaticPath
open SplayTree Relaxed

def wrap (o : Option Piece) (t : Tree) : Tree := match o with
  | none=>t
  | some a=>.node a.key t a.side

theorem clip_attach {x hi : Nat} (f : Frame Nat) (df : Direction x f) (skip : x∉f.sibling)
    (t : BinaryTree Nat) : clip x hi (f.attach t)=wrap (activePiece x hi f) (clip x hi t) := by
  rcases f with ⟨d,k,s⟩
  cases d
  · have kx : x<k := df.1 rfl
    by_cases kh : k≤hi
    · simp [Frame.attach,clip,activePiece,kx,kh,show ¬k<x by omega,show ¬hi<k by omega,
        wrap,clip_skip (hi:=hi) s skip]
    · simp [Frame.attach,clip,activePiece,kx,kh,show ¬k<x by omega,show hi<k by omega,wrap]
  · have kx : k<x := df.2 rfl
    simp [Frame.attach,clip,activePiece,kx,show ¬x<k by omega,wrap]

private theorem wrap_group (a b : Option Piece) (t : Tree) :
    (groupOf a b).foldl beforeGroup t=wrap b (wrap a t) := by
  cases a <;> cases b <;> rfl

theorem clip_reassemble {x hi : Nat} (fs : List (Frame Nat)) (t : BinaryTree Nat)
    (dirs : ∀f∈fs,Direction x f) (offs : ∀f∈fs,x∉f.sibling) :
    clip x hi (reassemble t fs)=(groups x hi fs).foldl beforeGroup (clip x hi t) := by
  induction fs using List.twoStepInduction generalizing t with
  | nil => rfl
  | singleton f => simpa [groups,wrap_group,wrap] using clip_attach (hi:=hi) f (dirs f (by simp)) (offs f (by simp)) t
  | cons_cons f g fs ih =>
    rw [reassemble_cons,reassemble_cons,ih _ (fun k m=>dirs k (by simp [m])) (fun k m=>offs k (by simp [m]))]
    simp only [groups,List.foldl_append,wrap_group]
    rw [clip_attach g (dirs g (by simp)) (offs g (by simp)),clip_attach f (dirs f (by simp)) (offs f (by simp))]

def extend (m : NearMatch) : Group→NearMatch
  | .single a => .single a.key a.side m
  | .double a b => .pair b.key b.side a.key a.side m

theorem packed_before (gs : List Group) (m : NearMatch) : (gs.foldl extend m).before=gs.foldl beforeGroup m.before := by
  induction gs generalizing m with
  | nil => rfl
  | cons a as ih => cases a <;> exact ih _

theorem packed_after (gs : List Group) (m : NearMatch) : (gs.foldl extend m).after=gs.foldl afterGroup m.after := by
  induction gs generalizing m with
  | nil => rfl
  | cons a as ih => cases a <;> exact ih _

theorem packed_source (gs : List Group) (m : NearMatch) : (gs.foldl extend m).sourceName=m.sourceName := by
  induction gs generalizing m with
  | nil => rfl
  | cons a as ih => cases a <;> exact ih _

theorem descend_bst (x : Nat) (t : BinaryTree Nat) (bst : t.IsBST) : (descend t x).1.IsBST := by
  induction t with
  | nil => simpa [descend,descend.go] using bst
  | node k l r il ir =>
    rcases Nat.lt_trichotomy x k with lt|eq|gt
    · rw [descend_node_lt lt];exact il (BinaryTree.IsBST_left_of_IsBST bst)
    · subst k;rw [descend_node_eq];exact bst
    · rw [descend_node_gt gt];exact ir (BinaryTree.IsBST_right_of_IsBST bst)

def Group.weight : Group→Nat | .single _=>1 | .double ..=>2

def Group.lonely : Group→Nat | .single _=>1 | .double ..=>0

def misses (x hi : Nat) (fs : List (Frame Nat)) : Nat := (fs.filter (fun f=>(activePiece x hi f).isNone)).length

theorem groups_volume (x hi : Nat) (fs : List (Frame Nat)) :
    ((groups x hi fs).map Group.weight).sum+misses x hi fs=fs.length := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton f => cases h:activePiece x hi f <;> simp [groups,misses,h,groupOf,Group.weight]
  | cons_cons f g fs ih =>
    cases h:activePiece x hi f <;> cases k:activePiece x hi g <;>
      simp [groups,misses,h,k,groupOf,Group.weight] at ih ⊢ <;> omega

theorem groups_singles (x hi : Nat) (fs : List (Frame Nat)) :
    ((groups x hi fs).map Group.lonely).sum≤misses x hi fs+1 := by
  induction fs using List.twoStepInduction with
  | nil => simp [groups,misses]
  | singleton f => cases h:activePiece x hi f <;> simp [groups,misses,h,groupOf,Group.lonely]
  | cons_cons f g fs ih =>
    cases h:activePiece x hi f <;> cases k:activePiece x hi g <;>
      simp [groups,misses,h,k,groupOf,Group.lonely] at ih ⊢ <;> omega

theorem packed_lonely (gs : List Group) (m : NearMatch) : (gs.foldl extend m).singles=m.singles+(gs.map Group.lonely).sum := by
  induction gs generalizing m with
  | nil => simp
  | cons a as ih => cases a <;> simp [extend,NearMatch.singles,Group.lonely,ih]; omega

theorem packed_weight (gs : List Group) (m : NearMatch) :
    2*(gs.foldl extend m).pairs+(gs.foldl extend m).singles=2*m.pairs+m.singles+(gs.map Group.weight).sum := by
  induction gs generalizing m with
  | nil => simp
  | cons a as ih =>
    cases a <;> simp only [List.foldl_cons,List.map_cons,List.sum_cons,Group.weight] <;>
      rw [ih] <;> simp [extend,NearMatch.singles,NearMatch.pairs] <;> omega

theorem actual_near {x hi : Nat} (T : BinaryTree Nat) (ord : T.IsBST) (member : x∈T) (xh : x≤hi) :
    ∃m : NearMatch, m.before=clip x hi T ∧ m.after=clip (x+1) hi (splay T x) ∧ m.sourceName=x ∧
      m.singles≤misses x hi (descend T x).2+1 ∧
      2*m.pairs+m.singles+misses x hi (descend T x).2=(descend T x).2.length := by
  obtain ⟨l,r,found⟩:=descend_contains' T x ord member
  let D:=search_facts x T ord
  have bst := descend_bst x T ord
  rw [found] at bst
  let fs := (descend T x).2
  let gs := groups x hi fs
  let M := NearMatch.source x (clip (x+1) hi r)
  refine ⟨gs.foldl extend M,?_,?_,packed_source gs M,?_,?_⟩
  · rw [packed_before,←descend_preserves_tree T x,found,clip_reassemble _ _ D.dirs D.offpath]
    have left := clip_empty_below x hi l (fun k m=>BinaryTree.lt_of_IsBST_left _ _ _ bst m)
    have right : x∉r := fun h=> (Nat.lt_irrefl x) (BinaryTree.gt_of_IsBST_right _ _ _ bst h)
    simp [gs,fs,M,NearMatch.before,clip,xh.not_gt,left,clip_skip r right]
  · have spl : splay T x=splayUp (.node x l r) fs := by
      unfold splay
      generalize H : descend T x = g at found ⊢
      rcases g with ⟨g,p⟩
      change g=.node x l r at found
      subst g
      change splayUp _ p=splayUp _ (descend T x).2
      rw [H]
    rw [spl,search_cascade fs D.dirs D.increasing,packed_after]
    rfl
  · rw [packed_lonely];simpa [M,NearMatch.singles,gs,fs] using groups_singles x hi fs
  · rw [packed_weight];simpa [M,NearMatch.singles,NearMatch.pairs,gs,fs] using groups_volume x hi fs

end DequeSplay.StaticPath
