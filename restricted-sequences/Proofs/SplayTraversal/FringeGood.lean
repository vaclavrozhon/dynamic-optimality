import SplayTraversal.FringeOrder

/-! A fresh opposite partner cannot cross an older protected, visible key
of the same exposed interval. This directly bounds the number of singles
on already marked sublabels. -/
namespace SplayTraversal.Fringe
open BinaryTree SplayTree SplayTraversal.Physical

def Adjacent (a b : Nat) (xs : List Nat) : Prop :=
  ∃p s,xs=p++a::b::s ∨ xs=p++b::a::s

theorem adjacent_gap {T : BinaryTree Nat} {x a b : Nat} (bst : T.IsBST)
    (h : Adjacent a b (visited T x)) :
    dep T b=dep T a+1 ∨ dep T a=dep T b+1 := by
  obtain ⟨p,s,h|h⟩:=h
  · exact .inl (immediate_levels bst h)
  · exact .inr (immediate_levels bst h)

theorem away_right {T : BinaryTree Nat} {u x y z : Nat} (bst : T.IsBST) (c : Covered T z u)
    (uy : u<y) (yz : y<z) (zx : z<x) (hy : y∈visited T x) (hz : z∈visited T x) : False := by
  have mid:=c.covers y (visited_mem hy) (Or.inr ⟨uy,yz⟩)
  have a:=depth_in_subtree bst c.whole mid yz.ne
  have b:=depth_below bst yz zx hy hz
  omega

theorem away_left {T : BinaryTree Nat} {u x y z : Nat} (bst : T.IsBST) (c : Covered T y u)
    (xy : x<y) (yz : y<z) (zu : z<u) (hy : y∈visited T x) (hz : z∈visited T x) : False := by
  have mid:=c.covers z (visited_mem hz) (Or.inl ⟨yz,zu⟩)
  have a:=depth_in_subtree bst c.whole mid yz.ne'
  have b:=depth_above bst xy yz hy hz
  omega

/-- On a right probe, a hit right-facing mark z excludes a fresh opposite
partner for every more distant interval key y. The fresh lifetime of z and q
is expressed by their actual future query dates. -/
theorem facing_right {m : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w)
    {u i dz dq : Fin m} (old : u < i) (zFuture : i < dz) (qFuture : i < dq) {y : Nat}
    (c : Covered (splaySeq T w i.castSucc) (w dz) (w u))
    (mark : w dz<w u) (yz : y<w dz) (zx : w dz<w i) (xq : w i<w dq)
    (hy : y∈visited (splaySeq T w i.castSucc) (w i))
    (hz : w dz∈visited (splaySeq T w i.castSucc) (w i))
    (hq : w dq∈visited (splaySeq T w i.castSucc) (w i)) :
    ¬Adjacent y (w dq) (visited (splaySeq T w i.castSucc) (w i)) := by
  have xu : w i<w u := lt_of_le_of_ne (le_of_not_gt (av u i dz old zFuture mark)) (distinct.ne old.ne')
  have qu : w dq<w u := by
    apply lt_of_le_of_ne _ (distinct.ne (old.trans qFuture).ne')
    exact le_of_not_gt (fun gt=>upper_block w bst has av old xu gt hq)
  let t:=splaySeq T w i.castSucc
  have inside:=c.covers (w dq) (visited_mem hq) (.inl ⟨zx.trans xq,qu⟩)
  have b:=seq_bst bst w i.castSucc
  have first:=depth_below b yz zx hy hz
  have next:=depth_in_subtree b c.whole inside (zx.trans xq).ne'
  intro pair
  have bad:=adjacent_gap b pair
  omega

/-- On a left probe, the previously queried upper guard and the future query
of q supply the reflected inequalities; no reflection of preorder is needed. -/
theorem facing_left {m : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w)
    {u i dq : Fin m} (old : u < i) (qFuture : i < dq) {y z : Nat}
    (c : Covered (splaySeq T w i.castSucc) y (w u))
    (mark : w u<y) (qx : w dq<w i) (xy : w i<y) (yz : y<z)
    (hy : y∈visited (splaySeq T w i.castSucc) (w i))
    (hz : z∈visited (splaySeq T w i.castSucc) (w i))
    (hq : w dq∈visited (splaySeq T w i.castSucc) (w i)) :
    ¬Adjacent z (w dq) (visited (splaySeq T w i.castSucc) (w i)) := by
  have ux : w u<w i := by
    apply lt_of_le_of_ne _ (distinct.ne old.ne)
    exact le_of_not_gt (fun down=>upper_block w bst has av old down mark hy)
  have uq : w u<w dq := by
    apply lt_of_le_of_ne _ (distinct.ne (old.trans qFuture).ne)
    exact le_of_not_gt (fun below=>av u i dq old qFuture below ux)
  have inside:=c.covers (w dq) (visited_mem hq) (.inr ⟨uq,qx.trans xy⟩)
  have b:=seq_bst bst w i.castSucc
  have first:=depth_above b xy yz hy hz
  have next:=depth_in_subtree b c.whole inside (qx.trans xy).ne
  intro pair
  have bad:=adjacent_gap b pair
  omega

#print axioms facing_right
#print axioms facing_left
end SplayTraversal.Fringe
