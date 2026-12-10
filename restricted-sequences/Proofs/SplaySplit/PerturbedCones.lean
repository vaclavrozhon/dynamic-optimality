import SplaySplit.PerturbedPhysical

/-! Winning intervals and losing cones for actual optional-single plans.
Every visited non-source vertex is either a true same-side double loser
or a winner with a literal between-key covering subtree. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Physical.Transfer SplayTraversal.Fringe

namespace Packing

theorem finish_member {T : BinaryTree Nat} {x y : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) :
    y ∈ p.finish T x ↔ y ∈ T := by
  rw [mem_iff_mem_toKeyList,p.finish_keys path,mem_iff_mem_toKeyList]

private theorem nonloser_winner {y : Nat} (p : Packing Nat)
    (seen : y ∈ p.frames.map Frame.key) (notLost : y ∉ p.losses) :
    ∃ d, y ∈ (p.groups d).map SplayTraversal.Physical.Group.winner := by
  induction p with
  | done => simp [frames] at seen
  | zig f p ih =>
    rcases List.mem_cons.mp seen with eq | tail
    · refine ⟨f.dir,?_⟩
      simp [groups,markSingle,SplayTraversal.Physical.Group.winner,eq]
    · obtain ⟨d,old⟩ := ih tail notLost
      exact ⟨d,by simp only [groups,List.map_append]; exact List.mem_append_right _ old⟩
  | double f g p ih =>
    by_cases same : f.dir = g.dir
    · have outer : y ≠ g.key := by
        intro eq; apply notLost; simp [losses,same,eq]
      have tail : y ∈ p.frames.map Frame.key ∨ y = f.key := by
        simp only [frames,List.map_cons,List.mem_cons] at seen
        tauto
      rcases tail with tail | eq
      · have next : y ∉ p.losses := fun mem => notLost (by simp [losses,same,mem])
        obtain ⟨d,old⟩ := ih tail next
        exact ⟨d,by simp only [groups,List.map_append]; exact List.mem_append_right _ old⟩
      · refine ⟨f.dir,?_⟩
        simp [groups,markPair,same,SplayTraversal.Physical.Group.winner,eq]
    · simp only [frames,List.map_cons,List.mem_cons] at seen
      rcases seen with eq | eq | tail
      · refine ⟨f.dir,?_⟩
        simp [groups,markPair,markSingle,same,SplayTraversal.Physical.Group.winner,eq]
      · refine ⟨g.dir,?_⟩
        simp [groups,markPair,markSingle,same,Ne.symm same,SplayTraversal.Physical.Group.winner,eq]
      · have next : y ∉ p.losses := by simpa [losses,same] using notLost
        obtain ⟨d,old⟩ := ih tail next
        exact ⟨d,by simp only [groups,List.map_append]; exact List.mem_append_right _ old⟩

theorem winner_cover {T : BinaryTree Nat} {x y : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2)
    (bst : T.IsBST) (has : x ∈ T) (seen : y ∈ visited T x)
    (notSource : y ≠ x) (notLost : y ∉ p.losses) :
    Nonempty (Covered (p.finish T x) y x) := by
  have frame : y ∈ p.frames.map Frame.key := by
    rw [visited_native bst has,←path] at seen
    rcases List.mem_append.mp seen with ray | source
    · exact List.mem_reverse.mp ray
    · simp at source; exact False.elim (notSource source)
  obtain ⟨d,winner⟩ := p.nonloser_winner frame notLost
  exact p.fresh_cover path bst has d winner

theorem cone_after_miss {T : BinaryTree Nat} {x y : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST)
    (has : x ∈ T) (ym : y ∈ T) (miss : y ∉ visited T x) :
    cone (p.finish T x) y = cone T y := by
  obtain ⟨l,r,focus,sub⟩ := cone_whole bst ym
  exact (Date.focus_eq (p.finish_bst path bst) (p.frozen path bst has sub
    (fun q => miss ((hit_root_iff bst has sub).2 q)))).trans focus.symm

theorem loss_excludes_cohit {T : BinaryTree Nat} {x y z : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (lost : y ∈ p.losses) (seen : z ∈ visited T x) (ne : z ≠ y) :
    z ∉ cone (p.finish T x) y := by
  have hit := p.loss_seen path bst has lost
  obtain ⟨l,r,sub,cl,cr⟩ := p.loser_firm path bst has (Date.initial_fresh T) (Date.initial_valid bst) lost
  change z ∉ (descend (p.finish T x) y).1
  rw [Date.focus_eq (p.finish_bst path bst) sub]
  intro zm
  rcases mem_node_iff.1 zm with eq | left | right
  · exact ne eq
  · have h := cl z left
    simp only [Date.paint,ite_eq_left seen,ite_eq_left hit] at h
    omega
  · have h := cr z right
    simp only [Date.paint,ite_eq_left seen,ite_eq_left hit] at h
    omega

private theorem fence {T A : BinaryTree Nat} {x y z : Nat} (bst : T.IsBST)
    (sub : WholeSubtree A T) (xa : x ∈ A) (ya : y ∈ A) (zm : z ∈ T) (outside : z ∉ A) :
    ∃ k ∈ SplayTraversal.Physical.visited T x, k ≠ y ∧ min y z ≤ k ∧ k ≤ max y z := by
  induction sub with
  | root => exact (outside zm).elim
  | @left root l r sub ih =>
    have smaller := lt_of_IsBST_left _ _ _ bst (sub.key_mem xa)
    have low := lt_of_IsBST_left _ _ _ bst (sub.key_mem ya)
    rw [SplayTraversal.Physical.visited,ite_eq_right smaller.ne,ite_eq_left smaller]
    rcases mem_node_iff.1 zm with rfl | left | right
    · exact ⟨_,List.mem_cons_self,by omega⟩
    · obtain ⟨k,hit,ne,lo,hi⟩ := ih (IsBST_left_of_IsBST bst) left
      exact ⟨k,List.mem_cons_of_mem _ hit,ne,lo,hi⟩
    · have := gt_of_IsBST_right _ _ _ bst right
      exact ⟨_,List.mem_cons_self,by omega⟩
  | @right root l r sub ih =>
    have bigger := gt_of_IsBST_right _ _ _ bst (sub.key_mem xa)
    have high := gt_of_IsBST_right _ _ _ bst (sub.key_mem ya)
    rw [SplayTraversal.Physical.visited,ite_eq_right bigger.ne',ite_eq_right (not_lt_of_ge bigger.le)]
    rcases mem_node_iff.1 zm with rfl | left | right
    · exact ⟨_,List.mem_cons_self,by omega⟩
    · have := lt_of_IsBST_left _ _ _ bst left
      exact ⟨_,List.mem_cons_self,by omega⟩
    · obtain ⟨k,hit,ne,lo,hi⟩ := ih (IsBST_right_of_IsBST bst) right
      exact ⟨k,List.mem_cons_of_mem _ hit,ne,lo,hi⟩

/-- A missed or losing key cannot acquire a new key in its rooted cone. -/
theorem cone_shrinks {T : BinaryTree Nat} {x y : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST)
    (has : x ∈ T) (ym : y ∈ T) (noWin : y ∈ visited T x → y ∈ p.losses) :
    ∀ z ∈ cone (p.finish T x) y, z ∈ cone T y := by
  intro z zm
  by_cases hit : y ∈ visited T x
  · obtain ⟨a,b,eq,sub⟩ := cone_whole bst ym
    obtain ⟨l,r,post,root⟩ := cone_whole (p.finish_bst path bst) ((p.finish_member path).2 ym)
    rw [post] at zm
    rw [eq]
    by_contra outside
    have original : z ∈ T := (p.finish_member path).1 (root.key_mem zm)
    obtain ⟨k,seen,ne,lo,hi⟩ := fence bst sub ((hit_root_iff bst has sub).1 hit) .here original outside
    have present := Date.interval_subtree root (p.finish_bst path bst)
      (.here : y ∈ (.node y l r : BinaryTree Nat)) zm ((p.finish_member path).2 (visited_mem seen)) lo hi
    exact p.loss_excludes_cohit path bst has (noWin hit) seen ne (post.symm ▸ present)
  · rwa [p.cone_after_miss path bst has ym hit] at zm

end Packing
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.winner_cover
#print axioms SplaySplit.Perturbed.Packing.cone_after_miss
#print axioms SplaySplit.Perturbed.Packing.loss_excludes_cohit
#print axioms SplaySplit.Perturbed.Packing.cone_shrinks
