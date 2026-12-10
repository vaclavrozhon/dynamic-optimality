import SplayLaminar.PacketRetirementSingles
import SplayTraversal.FringeMates
import SplayTraversal.FringeFrameTape

/-! The canonical near matching at an actual query keeps the genuine
pair partition of the original full search, including unmatched names. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed
open SplayTraversal.Fringe
open SplayTraversal.Physical (visited visited_native)

def ownTape : NearMatch → Slice
  | .source .. => []
  | .single y _ m => (y,.single)::ownTape m
  | .pair y _ z _ m => (y,.lose)::(z,.win)::ownTape m

private def groupTags : DequeSplay.StaticPath.Group → Slice
  | .single a => [(a.key,.single)]
  | .double a b => [(b.key,.lose),(a.key,.win)]

private theorem folded (gs : List DequeSplay.StaticPath.Group) (m : NearMatch) :
    ownTape (gs.foldl extend m)=gs.reverse.flatMap groupTags++ownTape m := by
  induction gs generalizing m with
  | nil => rfl
  | cons a gs ih =>
    rw [List.foldl_cons,ih]
    cases a <;> simp [groupTags,ownTape,extend,List.append_assoc]

private theorem raw_group (a b : Option Piece) :
    (groupOf a b).reverse.flatMap groupTags=taggedPair (a.map Piece.key) (b.map Piece.key) := by
  cases a <;> cases b <;> rfl

private theorem raw_sel (x hi : Nat) (f : Frame Nat) :
    (activePiece x hi f).map Piece.key=select (x+1) hi f.key := by
  by_cases yes:x<f.key ∧ f.key≤hi
  · have yes':x+1≤f.key ∧ f.key≤hi:=by omega
    simp [activePiece,select,yes,yes']
  · simp [activePiece,select,yes]

private theorem raw_tags (x hi : Nat) (fs : List (Frame Nat)) :
    (groups x hi fs).reverse.flatMap groupTags=frameTape (x+1) hi fs := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton f => simp [groups,frameTape,raw_group,raw_sel]
  | cons_cons f g fs ih => simp [groups,frameTape,raw_group,raw_sel,ih]

/-- No trimming heuristic: every singleton is literally the surviving
member of an original pair, or the original trailing singleton. -/
theorem actual_own_tape {x hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST)
    (has : x∈T) (xh : x≤hi) :
    ∃m : NearMatch, m.before=clip x hi T ∧ m.after=clip (x+1) hi (splay T x) ∧
      m.sourceName=x ∧ ownTape m=frameTape (x+1) hi (descend T x).2 := by
  obtain ⟨l,r,found⟩:=descend_contains' T x bst has
  let D:=search_facts x T bst
  have atX:=descend_bst x T bst
  rw [found] at atX
  let fs:=(descend T x).2
  let gs:=groups x hi fs
  let init:=NearMatch.source x (clip (x+1) hi r)
  refine ⟨gs.foldl extend init,?_,?_,packed_source gs init,?_⟩
  · rw [packed_before,←descend_preserves_tree T x,found,clip_reassemble _ _ D.dirs D.offpath]
    have left:=clip_empty_below x hi l (fun k h=>lt_of_IsBST_left _ _ _ atX h)
    have right:x∉r:=fun h=>(Nat.lt_irrefl x) (gt_of_IsBST_right _ _ _ atX h)
    simp [gs,fs,init,NearMatch.before,clip,xh.not_gt,left,clip_skip r right]
  · have spl:splay T x=splayUp (.node x l r) fs := by
      unfold splay
      generalize h:descend T x=q at found ⊢
      rcases q with ⟨v,p⟩
      change v=.node x l r at found
      subst v
      change splayUp _ p=splayUp _ (descend T x).2
      rw [h]
    rw [spl,search_cascade fs D.dirs D.increasing,packed_after]
    rfl
  · rw [folded]
    simpa [init,gs,fs,ownTape] using raw_tags x hi (descend T x).2

theorem own_single_mate {x hi y : Nat} {T : BinaryTree Nat} {m : NearMatch}
    (eq : ownTape m=frameTape (x+1) hi (descend T x).2) (single : (y,.single)∈ownTape m) :
    Top y (rayKeys (descend T x).2) ∨
      ∃q,(q≤x ∨ hi<q) ∧ Mates (descend T x).2 y q := by
  rcases singleton_mates _ (eq ▸ single) with top|⟨q,out,mat⟩
  · exact .inl top
  · exact .inr ⟨q,by omega,mat⟩

private theorem selected_bound {lo hi k y : Nat} (h : select lo hi k=some y) : y=k ∧ lo≤y ∧ y≤hi := by
  unfold select at h
  split at h
  next a => cases h; exact ⟨rfl,a⟩
  next => contradiction

private theorem seen_single {x hi y : Nat} (fs : List (Frame Nat))
    (sing : (y,.single)∈frameTape (x+1) hi fs) : y∈rayKeys fs ∧ x<y ∧ y≤hi := by
  induction fs using List.twoStepInduction with
  | nil => simp [frameTape] at sing
  | singleton f =>
    cases h:select (x+1) hi f.key with
    | none => simp [frameTape,h,taggedPair] at sing
    | some z =>
      have eq : y=z := by simpa [frameTape,h,taggedPair] using sing
      subst z
      obtain ⟨eq,bnd⟩:=selected_bound h
      exact ⟨by simp [rayKeys,eq],bnd⟩
  | cons_cons f g fs ih =>
    change (y,.single)∈frameTape (x+1) hi fs++taggedPair (select (x+1) hi f.key) (select (x+1) hi g.key) at sing
    rcases List.mem_append.1 sing with early|late
    · obtain ⟨yk,bounds⟩:=ih early
      have more : rayKeys (f::g::fs)=rayKeys fs++[g.key,f.key]:=by simp [rayKeys,List.append_assoc]
      exact ⟨more ▸ List.mem_append_left _ yk,bounds⟩
    · cases a:select (x+1) hi f.key <;> cases b:select (x+1) hi g.key <;>
        simp [a,b,taggedPair] at late
      · subst y
        obtain ⟨eq,bnd⟩:=selected_bound b
        exact ⟨by simp [eq,rayKeys],bnd⟩
      · subst y
        obtain ⟨eq,bnd⟩:=selected_bound a
        exact ⟨by simp [eq,rayKeys],bnd⟩

/-- Apart from both extremes of the actual upper ray, every actual
near singleton has a lower mate; it must be either retired here or
strictly below the old cut. -/
theorem own_single_partition {x hi lo y : Nat} {T : BinaryTree Nat} (bst : T.IsBST)
    (has : x∈T) {m : NearMatch} (eq : ownTape m=frameTape (x+1) hi (descend T x).2)
    (single : (y,.single)∈ownTape m) :
    y∈hitsIn (x+1) hi T x ∧ (Extreme y (hitsIn (x+1) hi T x) ∨
       (∃q,q<lo ∧ q<x ∧ Mates (descend T x).2 y q) ∨
       ∃q,lo≤q ∧ q<x ∧ Mates (descend T x).2 y q) := by
  obtain ⟨on,xy,yh⟩:=seen_single _ (eq ▸ single)
  have seen : y∈visited T x:=by
    rw [visited_native bst has]
    exact List.mem_append_left _ on
  refine ⟨List.mem_filter.2 ⟨seen,by simp [inRange,xy,yh]⟩,?_⟩
  rcases own_single_mate eq single with top|⟨q,out,mat⟩
  · left
    apply top_extreme bst (.inl (Nat.lt_succ_self x)) ⟨xy,yh⟩
    rw [visited_native bst has]
    exact top_append top _
  · have side:=mates_adj mat
    have qne:=frame_not_source bst (native_adj_hits side).2
    rcases out with small|big
    · have qx : q<x:=lt_of_le_of_ne small qne
      by_cases below:q<lo
      · exact .inr (.inl ⟨q,below,qx,mat⟩)
      · exact .inr (.inr ⟨q,Nat.le_of_not_lt below,qx,mat⟩)
    · left
      apply mixed_edge_extreme bst (.inl (Nat.lt_succ_self x)) ⟨xy,yh⟩
          (show ¬(x+1≤q ∧ q≤hi) by omega) (show ¬between y q x by unfold between;omega) qne
      rw [visited_native bst has]
      exact adjacent_append side _

open SplayLaminar.Packet.Retirement SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Native selected singleton work on one physical own row. The only
unpriced sites here have a literal lower frame outside the old interval.
All retiring lower partners are charged to distinct retiring names or
a decrease of the foreign-holder potential. -/
theorem own_single_budget_on {T : BinaryTree Nat} {x lo hi : Nat} (bst : T.IsBST) (has : x∈T)
    (lx : lo≤x) (f : Nat→Nat) (S E : Finset Nat) {m : NearMatch}
    (tape : ownTape m=frameTape (x+1) hi (descend T x).2)
    (picked : ∀y∈E,y∈S ∧ (y,.single)∈ownTape m)
    (sep : ∀p∈T,∀y∈T,lo≤p→p<x→x<y→y≤hi→f p≠f y) :
    E.card+mass f S (holders none (clip x hi T)) ≤
      3+(E.filter (fun y=>∃q,q<lo ∧ q<x ∧ Mates (descend T x).2 y q)).card+
      2*(S.filter (fun p=>lo≤p ∧ p<x)).card+mass f S (holders none (clip lo hi T)) := by
  let frame:= (descend T x).2
  let ray:=hitsIn (x+1) hi T x
  let edge:=E.filter (fun y=>Extreme y ray)
  let low:=E.filter (fun y=>∃q,q<lo ∧ q<x ∧ Mates frame y q)
  let retired:=E.filter (fun y=>∃q,lo≤q ∧ q<x ∧ Mates frame y q)
  have part (y : Nat) (ym : y∈E) :=own_single_partition (lo:=lo) bst has tape (picked y ym).2
  have ends:edge.card≤2:=extreme_count edge ray
    (fun y ym=>(part y (mem_filter.1 ym).1).1) (fun _ ym=>(mem_filter.1 ym).2)
  have sub:E⊆edge∪low∪retired:=by
    intro y ym
    rcases (part y ym).2 with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ym,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ym,h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨ym,h⟩)
  have cut:=physical_cut_singles_on bst has f S retired lo hi lx sep (by
    intro y ym
    obtain ⟨ye,mat⟩:=mem_filter.1 ym
    obtain ⟨_,bounds⟩:=seen_single _ (tape ▸ (picked y ye).2)
    exact ⟨(picked y ye).1,bounds.1,bounds.2,mat⟩)
  have n1:=card_le_card sub
  have n2:=card_union_le (edge∪low) retired
  have n3:=card_union_le edge low
  change E.card+_≤3+low.card+2*_+_
  omega

theorem own_single_budget {T : BinaryTree Nat} {x lo hi : Nat} (bst : T.IsBST) (has : x∈T)
    (lx : lo≤x) (f : Nat→Nat) (S E : Finset Nat) {m : NearMatch}
    (tape : ownTape m=frameTape (x+1) hi (descend T x).2)
    (picked : ∀y∈E,y∈S ∧ (y,.single)∈ownTape m)
    (sep : ∀p y,lo≤p→p<x→x<y→y≤hi→f p≠f y) :
    E.card+mass f S (holders none (clip x hi T)) ≤
      3+(E.filter (fun y=>∃q,q<lo ∧ q<x ∧ Mates (descend T x).2 y q)).card+
      2*(S.filter (fun p=>lo≤p ∧ p<x)).card+mass f S (holders none (clip lo hi T)) :=
  own_single_budget_on bst has lx f S E tape picked (fun p _ y _=>sep p y)

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.actual_own_tape
#print axioms SplayLaminar.Packet.own_single_partition
#print axioms SplayLaminar.Packet.own_single_budget
