import SplayLaminar.PacketCutDebt

/-! The entire past of a native different-color real holder of an
unselected target is fixed. Only an initial holder can survive until
its own passive color is retired. -/
namespace SplayLaminar.Packet.Retirement
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.StaticPath
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical.GapHolder
open SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

theorem holder_named {t : Tree} (ord : t.Ordered) {d p : Option Nat} {y : Nat}
    (edge : (y,d)∈holders p t) : y∈t.inorder ∧ d=smaller y p t := by
  induction t generalizing p with
  | nil=>simp [holders] at edge
  | node k l r il ir=>
    obtain ⟨ol,orr,lt,rt⟩:=node_bounds ord
    simp only [holders,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at edge
    rcases edge with ((⟨rfl,rfl⟩|left)|right)
    · simp [Tree.inorder,smaller]
    · obtain ⟨seen,eq⟩:=il ol left
      have yk:=lt y seen
      simp [Tree.inorder,seen,smaller,yk,yk.ne,eq]
    · obtain ⟨seen,eq⟩:=ir orr right
      have ky:=rt y seen
      simp [Tree.inorder,seen,smaller,ky.ne',not_lt_of_ge ky.le,eq]

private theorem not_released_to_real (t : Tree) (y p : Nat) : (y,some p)∉rootEdges none t := by
  induction t with
  | nil=>simp [rootEdges]
  | node x l r il ir=>simp [rootEdges,il]

theorem no_prior_cross (m : NearMatch) {y p : Nat} (absent : (y,some p)∉captured m)
    (after:(y,some p)∈holders none m.after) :
    (y,some p)∈holders none m.before := by
  have inR:(y,some p)∈holders none m.after+{(m.sourceName,none)}+
      released m (some m.sourceName)+priorCapture none m:=by simp [after]
  rw [←near_replace m none] at inR
  simp only [Multiset.mem_add] at inR
  rcases inR with ((old|root)|new)
  · exact old
  · exact (not_released_to_real _ _ _ root).elim
  · exact (absent new).elim

theorem unselected_near {S : Finset Nat} {f : Nat→Nat} (m : NearMatch)
    (chosen : ∀y p,(y,some p)∈captured m → f p≠f y → y∈S) {y p : Nat}
    (notChosen:y∉S) (cross:f p≠f y) (after:(y,some p)∈holders none m.after) :
    (y,some p)∈holders none m.before :=
  no_prior_cross m (fun edge=>notChosen (chosen y p edge cross)) after

/-- A per-row list whose positions are exactly the resets priced by
Capped FAR. Repeated labels cause no issue for the membership estimate. -/
def resetList (f : Nat→Nat) (previous : Option Nat) : Matching→List Nat
  | .done _=>[]
  | .single a _ m=>resetList f (some (f a)) m
  | .pair a _ b _ m=>
    if f a=f b ∧ previous=some (f b) then resetList f (some (f b)) m
    else b::resetList f (some (f b)) m

theorem resetList_length (f : Nat→Nat) (m : Matching) (p : Option Nat) :
    (resetList f p m).length=resets f p m := by
  induction m generalizing p with
  | done=>rfl
  | single a A m ih=>simpa [resetList,resets] using ih (some (f a))
  | pair a A b B m ih=>
    by_cases h:f a=f b ∧ p=some (f b) <;> simp [resetList,resets,h,ih,Nat.add_comm 1]

theorem new_foreign_reset (f : Nat→Nat) (m : Matching) (p : Option Nat) {y z : Nat}
    (hit : (y,some z)∈newEdges p m) (cross:f z≠f y) : y∈resetList f (p.map f) m := by
  induction m generalizing p with
  | done=>simp [newEdges] at hit
  | single a A m ih=>simpa [resetList] using ih (some a) hit
  | pair a A b B m ih=>
    simp only [newEdges,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩|old
    · simp [resetList,cross]
    · have past:=ih (some b) old
      simp only [resetList]
      split
      · exact past
      · exact List.mem_cons_of_mem _ past

theorem no_reissue {f : Nat→Nat} (m : Matching) {y p : Nat} (absent:y∉resetList f none m) (cross:f p≠f y)
    (after:(y,some p)∈holders none m.after) : (y,some p)∈holders none m.before := by
  have inR:(y,some p)∈holders none m.after+oldEdges m:=by simp [after]
  rw [←replace_holders m none] at inR
  rcases Multiset.mem_add.1 inR with old|new
  · exact old
  · exact (absent (new_foreign_reset _ _ none new cross)).elim

theorem unselected_far {S : Finset Nat} {f : Nat→Nat} (m : Matching)
    (chosen : ∀y∈resetList f none m,y∈S) {y p : Nat} (notChosen:y∉S) (cross:f p≠f y)
    (after:(y,some p)∈holders none m.after) : (y,some p)∈holders none m.before :=
  no_reissue m (fun hit=>notChosen (chosen y hit)) cross after

theorem unselected_clip {T : BinaryTree Nat} (bst : T.IsBST) {lo x hi y p : Nat} (lx:lo≤x)
    (edge:(y,some p)∈holders none (clip x hi T)) :
    (y,some p)∈holders none (clip lo hi T) := by
  obtain ⟨inc,eq⟩:=holder_named (clip_order _ _ _ bst) edge
  rw [clip_filter _ bst] at inc
  obtain ⟨live,rank⟩:=List.mem_filter.1 inc
  change decide (x≤y ∧ y≤hi)=true at rank
  have yr:=of_decide_eq_true rank
  have root:=clip_holder bst yr.1 yr.2 none (by simp)
  change smaller y none (clip x hi T)=_ at root
  have physical:whereLower y none T=some p ∧ x≤p ∧ p≤hi:=by
    have pure:= root.symm.trans eq.symm
    cases o:whereLower y none T with
    | none=>simp [o,keep] at pure
    | some q=>simpa [o,keep] using pure
  have before:=clip_preserves_interior bst (lx.trans yr.1) yr.2 (lx.trans physical.2.1) physical.2.2 physical.1
  have ym:y∈(clip lo hi T).inorder:=by
    rw [clip_filter _ bst]
    exact List.mem_filter.2 ⟨live,decide_eq_true ⟨lx.trans yr.1,yr.2⟩⟩
  exact before ▸ stored (clip_order _ _ _ bst) none ym

end
end SplayLaminar.Packet.Retirement
#print axioms SplayLaminar.Packet.Retirement.unselected_near
#print axioms SplayLaminar.Packet.Retirement.unselected_far
#print axioms SplayLaminar.Packet.Retirement.unselected_clip
