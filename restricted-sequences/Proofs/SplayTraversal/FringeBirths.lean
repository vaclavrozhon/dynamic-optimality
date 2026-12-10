import SplayTraversal.FringeMates

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical
open DequeSplay.StaticPath (Direction search_facts)

def NewlyMarked (fs : List (Frame Nat)) (y : Nat) : Prop :=
  ∃d : Dir,y∈(Physical.groups d fs).map Physical.Group.winner

private theorem inner_wins (f g : Frame Nat) :
    f.key∈(markPair f.dir f g).map Physical.Group.winner := by
  rcases f with ⟨d,k,u⟩; rcases g with ⟨e,l,v⟩
  cases d <;> cases e <;> simp [markPair,markSingle,Physical.Group.winner]

private theorem outer_wins {f g : Frame Nat} (diff : f.dir≠g.dir) :
    g.key∈(markPair g.dir f g).map Physical.Group.winner := by
  rcases f with ⟨d,k,u⟩; rcases g with ⟨e,l,v⟩
  cases d <;> cases e <;> simp_all [markPair,markSingle,Physical.Group.winner]

private theorem newly_later {fs : List (Frame Nat)} {y : Nat} (mark : NewlyMarked fs y)
    (f g : Frame Nat) : NewlyMarked (f::g::fs) y := by
  obtain ⟨d,h⟩:=mark
  exact ⟨d,by simp [Physical.groups,List.mem_map] at *; tauto⟩

private theorem lose_or_same_group {x lo hi y : Nat} {f g : Frame Nat} {r : Role}
    (dirF : Direction x f) (dirG : Direction x g)
    (seen : (y,r)∈taggedPair (select lo hi f.key) (select lo hi g.key))
    (absent : ∀d : Dir,y∉(markPair d f g).map Physical.Group.winner) :
    r=.lose ∨ (y=g.key ∧ ¬(lo≤f.key ∧ f.key≤hi) ∧ ¬between y f.key x) := by
  have nf:y≠f.key:=by rintro rfl; exact absent _ (inner_wins ..)
  by_cases fsel:lo≤f.key ∧ f.key≤hi <;> by_cases gsel:lo≤g.key ∧ g.key≤hi
  · have disj : (y=g.key ∧ r=.lose) ∨ (y=f.key ∧ r=.win) := by simpa [taggedPair,select,fsel,gsel] using seen
    exact .inl (disj.resolve_right (fun h=>nf h.1)).2
  · simp [taggedPair,select,fsel,gsel,nf] at seen
  · have yg:y=g.key := (show y=g.key ∧ r=.single by simpa [taggedPair,select,fsel,gsel] using seen).1
    have eq:f.dir=g.dir := by
      by_contra diff
      exact absent g.dir (yg ▸ outer_wins diff)
    refine .inr ⟨yg,fsel,?_⟩
    unfold between
    cases d:f.dir with
    | L =>
      have h:=dirF.1 d
      have z:=dirG.1 (eq ▸ d)
      omega
    | R =>
      have h:=dirF.2 d
      have z:=dirG.2 (eq ▸ d)
      omega
  · simp [taggedPair,select,fsel,gsel] at seen

theorem unmarked_role {x lo hi y : Nat} {r : Role} (fs : List (Frame Nat))
    (valid : ∀f∈fs,Direction x f) (seen : (y,r)∈frameTape lo hi fs) (absent : ¬NewlyMarked fs y) :
    r=.lose ∨ ∃q,¬(lo≤q ∧ q≤hi) ∧ ¬between y q x ∧ Mates fs y q := by
  induction fs using List.twoStepInduction with
  | nil=>simp [frameTape] at seen
  | singleton f=>
    by_cases chosen:lo≤f.key ∧ f.key≤hi
    · have h:y=f.key ∧ r=.single:=by simpa [frameTape,select,chosen,taggedPair] using seen
      exact False.elim (absent ⟨f.dir,by simp [Physical.groups,markSingle,Physical.Group.winner,h.1]⟩)
    · simp [frameTape,select,chosen,taggedPair] at seen
  | cons_cons f g fs ih=>
    change (y,r)∈frameTape lo hi fs++taggedPair (select lo hi f.key) (select lo hi g.key) at seen
    rcases List.mem_append.mp seen with rest|here
    · rcases ih (fun a h=>valid a (by simp [h])) rest (fun mark=>absent (newly_later mark f g)) with h|⟨q,b,s,mat⟩
      · exact .inl h
      · exact .inr ⟨q,b,s,.later f g mat⟩
    · rcases lose_or_same_group (valid f (by simp)) (valid g (by simp)) here (by
          intro d h; exact absent ⟨d,by simp only [Physical.groups,List.map_append]; exact List.mem_append_left _ h⟩)
          with h|⟨yg,notR,same⟩
      · exact .inl h
      · exact .inr ⟨f.key,notR,same,yg ▸ .flip f g fs⟩

#print axioms unmarked_role
end SplayTraversal.Fringe
