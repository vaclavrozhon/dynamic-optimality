import SplayTraversal.FringeBirths

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

theorem right_sublist (t : Tree) : (rightSpine t).Sublist t.inorder := by
  induction t with
  | nil=>exact .refl _
  | node k l r _ ir=>
    exact (ir.cons_cons k).trans (List.sublist_append_right l.inorder (k::r.inorder))

theorem surface_root {t : Tree} {y : Nat} (uniq : t.inorder.Nodup)
    (lt : y∈leftSpine t) (rt : y∈rightSpine t) : Top y (rightSpine t) := by
  cases t with
  | nil=>simp [leftSpine] at lt
  | node k l r=>
    rcases List.mem_cons.mp lt with eq|low
    · exact ⟨rightSpine r,by simp [rightSpine,eq]⟩
    rcases List.mem_cons.mp rt with eq|high
    · exact ⟨rightSpine r,by simp [rightSpine,eq]⟩
    have no:=(List.pairwise_append.mp uniq).2.2 y ((spine_members l).1 _ low) y
      (List.mem_cons_of_mem _ ((spine_members r).2 _ high))
    exact False.elim (no rfl)

theorem role_in_spine {m : Matching} {y : Nat} {r : Role} (h : (y,r)∈tape m) :
    y∈rightSpine m.before := by
  have name : y∈(tape m).map Prod.fst := List.mem_map.mpr ⟨(y,r),h,rfl⟩
  rw [tape_keys] at name
  rw [contour_before]
  exact List.mem_append_left _ name

theorem loser_drops {y : Nat} (m : Matching) (uniq : (rightSpine m.before).Nodup) (h : (y,.lose)∈tape m) :
    y∉rightSpine m.after := by
  induction m with
  | done t=>simp [tape] at h
  | single a A m ih=>
    have tail:(y,.lose)∈tape m:=by simpa [tape] using h
    have split:=List.nodup_cons.mp uniq
    have neq:y≠a:=fun eq=>split.1 (eq ▸ role_in_spine tail)
    simp only [Matching.after,rightSpine,List.mem_cons]
    exact fun z=>z.elim neq (ih split.2 tail)
  | pair a A b B m ih=>
    have split:=List.nodup_cons.mp uniq
    have second:=List.nodup_cons.mp split.2
    have either:y=a ∨ (y,.lose)∈tape m:=by simpa [tape] using h
    change y∉b::rightSpine m.after
    rcases either with rfl|tail
    · have no:y∉b::rightSpine m.before:=split.1
      exact fun mem=>no ((right_shrinks m).cons_cons b |>.subset mem)
    · have neq:y≠b:=fun eq=>second.1 (eq ▸ role_in_spine tail)
      exact fun mem=>(List.mem_cons.mp mem).elim neq (ih second.2 tail)

theorem surviving_loser {y : Nat} (m : Matching) (uniq : m.before.inorder.Nodup)
    (loss : (y,.lose)∈tape m) (later : OnSurface y m.after) : Top y (contacts m) := by
  have no:=loser_drops m ((right_sublist _).nodup uniq) loss
  have right:=role_in_spine loss
  have oldLeft : y∈leftSpine m.before := by
    have old:=later.resolve_left no
    cases m with
    | done t=>exact old
    | single a A m=>exact old
    | pair a A b B m=>
      exact (List.mem_cons.mp old).resolve_left (fun eq=>no (eq ▸ List.mem_cons_self))
  obtain ⟨s,eq⟩:=surface_root uniq oldLeft right
  rw [contour_before] at eq
  have mark : y∈(tape m).map Prod.fst := List.mem_map.mpr ⟨(y,.lose),loss,rfl⟩
  rw [tape_keys] at mark
  cases e : contacts m with
  | nil=>simp [e] at mark
  | cons a as=>rw [e] at eq; exact ⟨as,by rw [(List.cons.inj eq).1]⟩

theorem reverse_inorder (t : Tree) : (reverseTree t).inorder=t.inorder.reverse := by
  induction t <;> simp_all [reverseTree,Tree.inorder,List.append_assoc]

theorem touched_extreme {T : BinaryTree Nat} {x lo hi y : Nat} (bst : T.IsBST)
    (out : x<lo ∨ hi<x) (bounds : lo≤hi) (first : Top y (hitsIn lo hi T x)) :
    Extreme y (hitsIn lo hi T x) := by
  obtain ⟨tail,h⟩:=first
  rcases out with lt|gt
  · have sort:=(spine_order (clip lo hi T) (clip_order _ _ T bst)).1.sublist (prefix_from_left T bst lt bounds).sublist
    rw [h] at sort ⊢
    right; intro z zh
    exact (List.mem_cons.mp zh).elim (fun e=>by omega) (fun h=>(List.pairwise_cons.mp sort).1 z h |>.le)
  · have sort:=(spine_order (clip lo hi T) (clip_order _ _ T bst)).2.sublist (prefix_from_right T bst gt bounds).sublist
    rw [h] at sort ⊢
    left; intro z zh
    exact (List.mem_cons.mp zh).elim (fun e=>by omega) (fun h=>(List.pairwise_cons.mp sort).1 z h |>.le)

/-- Every touched interval name that fails to receive a fresh protected
subtree but stays on the post-row surface is one of the two end contacts. -/
theorem unmarked_survivor {T : BinaryTree Nat} {x lo hi y : Nat} (bst : T.IsBST) (has : x∈T)
    (out : x<lo ∨ hi<x) (bounds : lo≤hi) (hit : y∈hitsIn lo hi T x)
    (present : OnSurface y (clip lo hi (splay T x)))
    (absent : ¬NewlyMarked (descend T x).2 y) : Extreme y (hitsIn lo hi T x) := by
  have own : lo≤y ∧ y≤hi := by simpa [inRange] using (List.mem_filter.mp hit).2
  let view (t : Tree) := if x<lo then reverseTree t else t
  have real : ∃m : Matching,m.before=view (clip lo hi T) ∧ m.after=view (clip lo hi (splay T x)) ∧
      tape m=frameTape lo hi (descend T x).2 ∧ contacts m=hitsIn lo hi T x := by
    rcases out with near|far
    · simpa [view,near] using genuine_tape_left T bst has near bounds
    · simpa [view,show ¬x<lo by omega] using genuine_tape_right T bst has far bounds
  obtain ⟨m,pre,post,roles,seen⟩:=real
  have mh : y∈(tape m).map Prod.fst := by rwa [tape_keys,seen]
  obtain ⟨⟨k,r⟩,hr,eq⟩:=List.mem_map.mp mh
  change k=y at eq
  subst k
  have full:=search_facts x T bst
  rcases unmarked_role _ full.dirs (roles ▸ hr) absent with loser|⟨q,no,same,pair⟩
  · subst r
    have uniq : m.before.inorder.Nodup := by
      have u : (clip lo hi T).inorder.Nodup := (clip_order lo hi T bst).imp (fun h=>Nat.ne_of_lt h)
      rw [pre]
      by_cases left:x<lo <;> simpa [view,left,reverse_inorder] using u
    have surface : OnSurface y m.after := by
      rw [post]; by_cases left:x<lo <;> simpa [view,left] using present
    exact touched_extreme bst out bounds (seen ▸ surviving_loser m uniq hr surface)
  · have adj:=mates_adj pair
    have ne:=frame_not_source bst (native_adj_hits adj).2
    apply mixed_edge_extreme bst out own no same ne
    rw [visited_native bst has]
    exact adjacent_append adj _

#print axioms unmarked_survivor
end SplayTraversal.Fringe
