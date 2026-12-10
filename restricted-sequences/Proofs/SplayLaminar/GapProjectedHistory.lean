import SplayLaminar.GapProjection

/-! Native FAR, own MIN and passive clipping all restrict to the same
gap tree. The charge of a passive move is its exact marked size drop. -/
namespace SplayLaminar.GapProjection
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.ArmWord

def shape (Z : Finset Nat) (cap : Nat) (t : Tree) : Tree :=
  ((cut Z cap t).map Piece.tree).getD .nil

theorem shape_eq {Z : Finset Nat} {cap : Nat} {t : Tree} {p : Piece}
    (truth : cut Z cap t=some p) : shape Z cap t=p.tree := by simp [shape,truth]

theorem ordered_shape {Z : Finset Nat} {cap : Nat} {t : Tree} (mark : cap∈Z)
    (h : (t.inorder++[cap]).Pairwise (·<·)) : (shape Z cap t).Ordered := by
  obtain ⟨p,hp⟩:=has_cap Z mark t
  exact shape_eq hp ▸ ordered h hp

theorem size_shape {Z : Finset Nat} {cap : Nat} {t : Tree}
    (ordered : (t.inorder++[cap]).Nodup) : (shape Z cap t).inorder.length ≤ Z.card := by
  cases hp:cut Z cap t with
  | none => simp [shape,hp,inorder]
  | some p =>
    rw [shape_eq hp]
    have val:=leaves_cut Z cap t
    rw [hp] at val
    change p.tree.inorder++[p.last]=_ at val
    let l := (t.inorder++[cap]).filter (fun x=>decide (x∈Z))
    have nd:l.Nodup:=ordered.filter _
    have sub:l.toFinset⊆Z := fun x hx=> of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hx)).2
    have bound:=Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at bound
    change p.tree.inorder++[p.last]=l at val
    have len:=congrArg List.length val
    simp at len
    omega

theorem near_step {Z : Finset Nat} {cap : Nat} (m : NearMatch)
    (mark : m.sourceName∈Z) (base : (nearBase Z cap m).isSome=true) :
    History (shape Z cap m.before) (shape Z cap m.after)
      (1+if nearPairs Z cap m=0 then 0 else nearSingles Z cap m) (nearPairs Z cap m) := by
  obtain ⟨r⟩:=restrict_near Z m cap mark base
  rw [shape_eq r.pre,shape_eq r.post,←r.pairs,←r.singles]
  simpa using History.next (Action.near r.shadow) (History.nil r.shadow.after)

theorem far_step {Z : Finset Nat} {cap : Nat} (m : Matching) (mark : cap∈Z) :
    History (shape Z cap m.before) (shape Z cap m.after) (farCost Z m) 0 := by
  obtain ⟨r⟩:=restrict_far Z cap mark m
  rw [shape_eq r.pre,shape_eq r.post,←r.cost]
  simpa using History.next (Action.far r.shadow) (History.nil r.shadow.after)

def popFirst : Tree → Tree
  | .nil => .nil
  | .node _ .nil r => r
  | .node x l@(.node ..) r => .node x (popFirst l) r

def strip : Option Piece → Option Piece
  | none | some ⟨.nil,_⟩ => none
  | some ⟨t@(.node ..),cap⟩ => some ⟨popFirst t,cap⟩

theorem strip_glue (p : Piece) (q : Option Piece) :
    strip (glue (some p) q)=glue (strip (some p)) q := by
  obtain ⟨t,x⟩:=p
  cases q with
  | none => cases t <;> rfl
  | some q => cases q; cases t <;> simp [strip,glue,join,popFirst]

theorem passive_same {Z : Finset Nat} (m : NearMatch) (cap : Nat)
    (zero : m.pairs=0) (unmarked : m.sourceName∉Z) :
    cut Z cap m.before=cut Z cap m.after := by
  induction m generalizing cap with
  | source x r =>
    change x∉Z at unmarked
    simp [NearMatch.before,NearMatch.after,cut,unmarked,glue]
  | single a A m ih =>
    change m.pairs=0 at zero
    change m.sourceName∉Z at unmarked
    simp only [NearMatch.before,NearMatch.after,cut,ih a zero unmarked]
  | pair b B a A m ih => simp [NearMatch.pairs] at zero

theorem passive_strip {Z : Finset Nat} (m : NearMatch) (cap : Nat)
    (zero : m.pairs=0) (marked : m.sourceName∈Z) :
    ∃p,cut Z cap m.before=some p ∧ cut Z cap m.after=strip (some p) := by
  induction m generalizing cap with
  | source x r =>
    change x∈Z at marked
    cases k:cut Z cap r with
    | none => exact ⟨⟨.nil,x⟩,by simp [NearMatch.before,cut,k,marked,glue],by simpa [NearMatch.after,strip] using k⟩
    | some p => exact ⟨join ⟨.nil,x⟩ p,by simp [NearMatch.before,cut,k,marked,glue],
        by simpa [NearMatch.after,strip,join,popFirst] using k⟩
  | single a A m ih =>
    obtain ⟨p,hp,ha⟩:=ih a zero marked
    cases k:cut Z cap A with
    | none =>
      exact ⟨p,by simp [NearMatch.before,cut,k,hp,glue],
        by simp [NearMatch.after,cut,k,ha,glue];cases p with | mk t x => cases t <;> rfl⟩
    | some q =>
      refine ⟨join p q,by simp [NearMatch.before,cut,k,hp,glue],?_⟩
      simpa [NearMatch.after,cut,k,ha,glue] using (strip_glue p (some q)).symm
  | pair b B a A m ih => simp [NearMatch.pairs] at zero

private theorem passive_model (x : Nat) (l r : Tree) :
    ∃m : NearMatch,m.before=.node x l r ∧ m.after=popFirst (.node x l r) ∧ m.pairs=0 := by
  induction l generalizing x r with
  | nil => exact ⟨.source x r,rfl,by simp [NearMatch.after,popFirst],rfl⟩
  | node v L R ih _ =>
    obtain ⟨m,hp,ha,hz⟩:=ih v R
    exact ⟨.single x r m,by simp [NearMatch.before,hp],by simp [NearMatch.after,popFirst,ha],hz⟩

theorem passive_step {Z : Finset Nat} {cap : Nat} (m : NearMatch) (capmark : cap∈Z)
    (zero : m.pairs=0) :
    ∃p,History (shape Z cap m.before) (shape Z cap m.after) p 0 ∧
      (shape Z cap m.after).inorder.length+p=(shape Z cap m.before).inorder.length := by
  by_cases mark:m.sourceName∈Z
  · obtain ⟨P,hp,ha⟩:=passive_strip m cap zero mark
    obtain ⟨q,hq⟩:=has_cap Z capmark m.after
    rw [hq] at ha
    obtain ⟨t,z⟩:=P
    cases t with
    | nil => simp [strip] at ha
    | node x l r =>
      rw [shape_eq hp,shape_eq hq]
      change some q=some ⟨popFirst (.node x l r),z⟩ at ha
      cases Option.some.inj ha
      obtain ⟨m',pre,post,empty⟩:=passive_model x l r
      have h : History m'.before m'.after 1 0 := by simpa [empty] using History.next (Action.near m') (History.nil m'.after)
      have size:=congrArg List.length m'.inorder
      rw [pre,post] at h
      rw [pre,post,List.length_cons] at size
      exact ⟨1,h,size.symm⟩
  · have eq:=passive_same m cap zero mark
    have same:shape Z cap m.before=shape Z cap m.after := by unfold shape;rw [eq]
    rw [same]
    exact ⟨0,.nil _,by omega⟩

#print axioms near_step
#print axioms far_step
#print axioms passive_step
end SplayLaminar.GapProjection
