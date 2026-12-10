import SplayTraversal.FringeVisits
import Splay.PathLookRestore

/-! A physical exterior row that hits both endpoints of a virgin interval has
already visited every interval key that can appear on any later exterior row. -/

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath
open BinaryTree SplayTree SplayTraversal.Physical

theorem spine_members (t : Tree) :
    (∀y∈leftSpine t,y∈t.inorder) ∧ (∀y∈rightSpine t,y∈t.inorder) := by
  induction t with
  | nil => simp [leftSpine,rightSpine]
  | node k l r il ir =>
    constructor
    · intro y hit
      rcases List.mem_cons.mp hit with rfl|m
      · simp [Tree.inorder]
      · exact List.mem_append_left _ (il.1 _ m)
    · intro y hit
      rcases List.mem_cons.mp hit with rfl|m
      · simp [Tree.inorder]
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ir.2 _ m))

theorem node_bounds {k : Nat} {l r : Tree} (ord : (DequeSplay.Tree.node k l r).Ordered) :
    l.Ordered ∧ r.Ordered ∧ (∀x∈l.inorder,x<k) ∧ (∀x∈r.inorder,k<x) := by
  change (l.inorder++k::r.inorder).Pairwise (·<·) at ord
  obtain ⟨ol,okr,joint⟩ := List.pairwise_append.mp ord
  obtain ⟨kl,orr⟩ := List.pairwise_cons.mp okr
  exact ⟨ol,orr,fun a h=>joint a h k (by simp),kl⟩

theorem spine_order (t : Tree) (ord : t.Ordered) :
    (leftSpine t).Pairwise (·>·) ∧ (rightSpine t).Pairwise (·<·) := by
  induction t with
  | nil => simp [leftSpine,rightSpine]
  | node k l r il ir =>
    obtain ⟨ol,orr,small,big⟩:=node_bounds ord
    exact ⟨List.pairwise_cons.mpr ⟨fun a h=>small a ((spine_members _).1 _ h),(il ol).1⟩,
      List.pairwise_cons.mpr ⟨fun a h=>big a ((spine_members _).2 _ h),(ir orr).2⟩⟩

private theorem terminal_prefix {R : Nat→Nat→Prop} {xs ys : List Nat} {a : Nat}
    (pref : xs.IsPrefix ys) (sorted : ys.Pairwise R) (terminal : a∈xs)
    (last : ∀y∈ys,¬R a y) : xs=ys := by
  obtain ⟨zs,rfl⟩:=pref
  have none : zs=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    exact last y (List.mem_append_right _ hy) ((List.pairwise_append.mp sorted).2.2 a terminal y hy)
  simp [none]

theorem whole_left {lo hi : Nat} (t : Tree) (ord : t.Ordered)
    (range : ∀y∈t.inorder,lo≤y ∧ y≤hi) {xs : List Nat}
    (pref : xs.IsPrefix (leftSpine t)) (a : lo∈xs) (b : hi∈xs)
    {z : Nat} (surface : OnSurface z t) : z∈xs := by
  have eq:=terminal_prefix pref (spine_order t ord).1 a
    (fun y hy=>Nat.not_lt.mpr (range _ ((spine_members _).1 _ hy)).1)
  rw [eq] at b ⊢
  rcases surface with on|on
  · cases t with
    | nil => exact False.elim (List.not_mem_nil on)
    | node k l r =>
      have ⟨_,_,small,big⟩:=node_bounds ord
      have cap:= (range k (by simp [Tree.inorder])).2
      have root : hi=k := by
        rcases List.mem_cons.mp b with e|h
        · exact e
        · have :=small _ ((spine_members _).1 _ h)
          omega
      rcases List.mem_cons.mp on with e|h
      · simp [leftSpine,e]
      · have hz:=big _ ((spine_members _).2 _ h)
        have upper:=(range z ((spine_members _).2 _ on)).2
        omega
  · exact on

theorem whole_right {lo hi : Nat} (t : Tree) (ord : t.Ordered)
    (range : ∀y∈t.inorder,lo≤y ∧ y≤hi) {xs : List Nat}
    (pref : xs.IsPrefix (rightSpine t)) (a : lo∈xs) (b : hi∈xs)
    {z : Nat} (surface : OnSurface z t) : z∈xs := by
  have eq:=terminal_prefix pref (spine_order t ord).2 b
    (fun y hy=>Nat.not_lt.mpr (range _ ((spine_members _).2 _ hy)).2)
  rw [eq] at a ⊢
  rcases surface with on|on
  · exact on
  · cases t with
    | nil => exact False.elim (List.not_mem_nil on)
    | node k l r =>
      have ⟨_,_,small,big⟩:=node_bounds ord
      have cap:= (range k (by simp [Tree.inorder])).1
      have root : lo=k := by
        rcases List.mem_cons.mp a with e|h
        · exact e
        · have :=big _ ((spine_members _).2 _ h)
          omega
      rcases List.mem_cons.mp on with e|h
      · simp [rightSpine,e]
      · have hz:=small _ ((spine_members _).1 _ h)
        have lower:=(range z ((spine_members _).1 _ on)).1
        omega

theorem exposure {lo hi x z : Nat} (T : BinaryTree Nat) (bst : T.IsBST)
    (bounds : lo≤hi) (out : x<lo ∨ hi<x)
    (a : lo∈hitsIn lo hi T x) (b : hi∈hitsIn lo hi T x)
    (surface : OnSurface z (clip lo hi T)) : z∈hitsIn lo hi T x := by
  rcases out with left|right
  · exact whole_left _ (clip_order lo hi T bst) (clip_range lo hi T)
      (prefix_from_left T bst left bounds) a b surface
  · exact whole_right _ (clip_order lo hi T bst) (clip_range lo hi T)
      (prefix_from_right T bst right bounds) a b surface

/-- A full exposure bounds every future visit on the same virgin interval,
even with any number of intervening successful searches from either side. -/
theorem future_subset {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (bounds : lo≤hi) (s i : Fin m)
    (leTime : s ≤ i) (exterior : ∀j : Fin m,s ≤ j → j ≤ i → w j<lo ∨ hi<w j)
    (a : lo∈hitsIn lo hi (splaySeq T w s.castSucc) (w s))
    (b : hi∈hitsIn lo hi (splaySeq T w s.castSucc) (w s)) {z : Nat}
    (hit : z∈hitsIn lo hi (splaySeq T w i.castSucc) (w i)) :
    z∈hitsIn lo hi (splaySeq T w s.castSucc) (w s) := by
  apply exposure _ (seq_bst bst _ _) bounds (exterior s (by rfl) leTime) a b
  apply seq_surface w bst has bounds s.castSucc i.castSucc leTime
    (fun j sj ji=>exterior j sj (Nat.le_of_lt ji))
  exact visit_surface _ (seq_bst bst _ _) (exterior i leTime (by rfl)) bounds hit

#print axioms exposure
#print axioms future_subset
end SplayTraversal.Fringe
