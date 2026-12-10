import SplayTraversal.FringeSingleSpan

/-! Every earlier outer-contour point between two true contacts is itself a
true contact. A surviving loser can lie only at an endpoint of that range. -/
namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

def middle (y : Nat) (xs : List Nat) := (∃a∈xs,a<y) ∧ ∃b∈xs,y<b

theorem middle_not_extreme {y : Nat} {xs : List Nat} (m : middle y xs) : ¬Extreme y xs := by
  obtain ⟨⟨a,ah,lt⟩,b,bh,gt⟩:=m
  rintro (low|high)
  · exact lt.not_ge (low a ah)
  · exact gt.not_ge (high b bh)

theorem contour_order {t : Tree} (ord : t.Ordered) {a b : Nat}
    (l : a∈leftSpine t) (r : b∈rightSpine t) : a≤b := by
  cases t with
  | nil=>simp [leftSpine] at l
  | node k s u=>
    have ⟨_,_,low,high⟩:=node_bounds ord
    have ak:a≤k:=(List.mem_cons.mp l).elim (fun e=>e.le) (fun m=>(low _ ((spine_members _).1 _ m)).le)
    have kb:k≤b:=(List.mem_cons.mp r).elim (fun e=>e.ge) (fun m=>(high _ ((spine_members _).2 _ m)).le)
    exact ak.trans kb

theorem full_middle {lo hi x y : Nat} {T : BinaryTree Nat} (bst : T.IsBST)
    (bounds : lo≤hi) (out : x<lo ∨ hi<x) (point : OnSurface y (clip lo hi T)) (m : middle y (hitsIn lo hi T x)) :
    y∈hitsIn lo hi T x := by
  obtain ⟨⟨a,ha,ay⟩,b,hb,yb⟩:=m
  have ord:=clip_order lo hi T bst
  have ranked:=spine_order _ ord
  rcases out with near|far
  · have pref:=prefix_from_left T bst near bounds
    have inside : y∈leftSpine (clip lo hi T) := point.resolve_left (fun r=>yb.not_ge (contour_order ord (pref.subset hb) r))
    obtain ⟨s,eq⟩:=pref
    rw [←eq] at inside
    rcases List.mem_append.mp inside with yes|more
    · exact yes
    · have law:=ranked.1
      rw [←eq] at law
      exact False.elim (ay.not_gt ((List.pairwise_append.mp law).2.2 a ha y more))
  · have pref:=prefix_from_right T bst far bounds
    have inside:y∈rightSpine (clip lo hi T) := point.resolve_right (fun l=>ay.not_ge (contour_order ord l (pref.subset ha)))
    obtain ⟨s,eq⟩:=pref
    rw [←eq] at inside
    rcases List.mem_append.mp inside with yes|more
    · exact yes
    · have law:=ranked.2
      rw [←eq] at law
      exact False.elim (yb.not_gt ((List.pairwise_append.mp law).2.2 b hb y more))

theorem lost_middle {T : BinaryTree Nat} {lo hi x y : Nat} (bst : T.IsBST) (has : x∈T)
    (out : x<lo ∨ hi<x) (bounds : lo≤hi) (m : middle y (hitsIn lo hi T x))
    (loss : (y,.lose)∈frameTape lo hi (descend T x).2) : ¬OnSurface y (clip lo hi (splay T x)) := by
  obtain ⟨match',pre,post,roles,names⟩:=scene_match T bst has out bounds
  have u:(clip lo hi T).inorder.Nodup := (clip_order lo hi T bst).imp (fun h=>Nat.ne_of_lt h)
  have uniq : match'.before.inorder.Nodup := by
    rw [pre]; by_cases lt:x<lo <;> simpa [sided,lt,reverse_inorder] using u
  intro live
  have current : OnSurface y match'.after := by
    rw [post]; by_cases lt:x<lo <;> simpa [sided,lt] using live
  exact middle_not_extreme m (touched_extreme bst out bounds (names ▸ surviving_loser match' uniq (roles ▸ loss) current))

theorem middle_marked_next {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) {i : Fin m} (out : w i<lo ∨ hi<w i) (bounds : lo≤hi)
    {y : Nat} (mid : middle y (rowHits T w i lo hi))
    (post : OnSurface y (clip lo hi (splaySeq T w i.succ))) : markedAt T w i.succ lo hi y := by
  rw [splaySeq_succ] at post
  have ord:=seq_bst bst w i.castSucc
  have member:=seq_member (has i) w i.castSucc
  have before:=surface_splay _ ord member out bounds post
  have touch:=full_middle ord bounds out before mid
  apply now_mark w bst has out
  by_contra miss
  exact middle_not_extreme mid (unmarked_survivor ord member out bounds touch post miss)

#print axioms full_middle
#print axioms lost_middle
#print axioms middle_marked_next
end SplayTraversal.Fringe
