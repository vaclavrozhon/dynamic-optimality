import SplayLaminar.SparseSkeleton
import SplayLaminar.PhysicalSites

/-! Fork scheduling depends only on the requested tree. Every visit used
by this window family is a genuine search in the larger physical BST. -/
namespace SplayLaminar.Preorder.Execution
open SplayTraversal.Physical SplayOrdinary SplayTree BinaryTree Finset
noncomputable section
variable (H : Execution)

theorem hull_inside_physical_cell {D : Finset Nat} {t : Fin H.dates} {y : Nat}
    (pos : (forks D (H.row t.val)).Nonempty)
    (inHull : (hull D (H.row t.val)).Has (color D y)) : InComponent H.word t y := by
  let Z:=forks D (H.row t.val)
  have left:=mem_filter.1 (Z.min'_mem pos)
  have right:=mem_filter.1 (Z.max'_mem pos)
  obtain ⟨lo,hi⟩:=hull_end pos
  apply component_convex (H.subtree_in_component t left.2) (H.subtree_in_component t right.2)
  · by_contra! low
    have strict:=color_strict low (Or.inr left.1)
    have lower:=inHull.1
    change color D y<color D (Z.min' pos) at strict
    change (hull D (H.row t.val)).lo=color D (Z.min' pos) at lo
    omega
  · by_contra! high
    have strict:=color_strict high (Or.inl right.1)
    have upper:=inHull.2
    change color D (Z.max' pos)<color D y at strict
    change (hull D (H.row t.val)).hi=color D (Z.max' pos)+1 at hi
    omega

def sparseHits (T : BinaryTree Nat) (i : Fin H.dates) :=
  visited (splaySeq T H.word i.castSucc) (H.word i)

def componentHits (T : BinaryTree Nat) (i : Fin H.dates) : List Nat := by
  classical
  exact (H.sparseHits T i).filter (fun x=>decide (InComponent H.word i x))

theorem componentHits_mem {T : BinaryTree Nat} {i : Fin H.dates} {y : Nat} :
    y∈H.componentHits T i ↔ y∈H.sparseHits T i ∧ InComponent H.word i y := by
  classical
  simp [componentHits]

def sparseWindows (T : BinaryTree Nat) (bst : T.IsBST) (has : ∀i,H.word i∈T)
    (D : Finset Nat) : Windows (2*D.card+1) where
  active := H.active D
  query := (H.windows D).query
  visited := fun t j=>∃ ht : t<H.dates,∃y∈H.componentHits T ⟨t,ht⟩,color D y=j
  valid := (H.windows D).valid
  shrinks := (H.windows D).shrinks
  disjoint := (H.windows D).disjoint
  virgin := (H.windows D).virgin
  between := by
    intro s u t A B j su ut am bm join inB positive
    obtain ⟨ps,rfl⟩:=H.mem_active.1 am
    obtain ⟨pt,rfl⟩:=H.mem_active.1 bm
    obtain ⟨hu,y,hit,rfl⟩:=positive
    let U : Fin H.dates:=⟨u,hu⟩
    let V : Fin H.dates:=⟨t,pt.1⟩
    have activeY : InComponent H.word V y:=H.hull_inside_physical_cell pt.2 inB
    have aligned : InComponent H.word U (H.word V):=
      hit_future_component bst has H.avoids231 H.word_injective (show U<V from ut) activeY (H.componentHits_mem.1 hit).1
    have keyIn:=H.antichain_source (show U<V from ut) aligned
    have down := (H.after ut pt.1).2 (H.word V) keyIn (request_key _)
    obtain ⟨z,zs,zt⟩:=hull_overlap H.inputBST (H.row_mem ps.1) (H.row_mem pt.1) ps.2 pt.2 join
    have up:=(H.after su hu).2 z zs (down.key_mem zt)
    obtain ⟨f,fm⟩:=pt.2
    have pu : (forks D (H.row u)).Nonempty :=
      ⟨f,mem_filter.2 ⟨(mem_filter.1 fm).1,down.key_mem (mem_filter.1 fm).2⟩⟩
    exact ⟨_,H.mem_active.2 ⟨⟨hu,pu⟩,rfl⟩,hull_order down pt.2,hull_order up pu⟩

def sparseSites (T : BinaryTree Nat) : Finset (Nat×Nat) :=
  univ.biUnion (fun i : Fin H.dates=>(H.componentHits T i).toFinset.image (fun x=>(i.val,x)))

theorem sparseSites_mem {T : BinaryTree Nat} {t x : Nat} :
    (t,x)∈H.sparseSites T ↔ ∃ht : t<H.dates,x∈H.componentHits T ⟨t,ht⟩ := by
  constructor
  · intro m
    obtain ⟨i,_,on⟩:=mem_biUnion.1 m
    obtain ⟨y,ys,eq⟩:=mem_image.1 on
    cases eq
    exact ⟨i.isLt,List.mem_toFinset.1 ys⟩
  · rintro ⟨ht,hm⟩
    exact mem_biUnion.2 ⟨⟨t,ht⟩,mem_univ _,mem_image.2 ⟨_,List.mem_toFinset.2 hm,rfl⟩⟩

def sparseScene (T : BinaryTree Nat) (bst : T.IsBST) (has : ∀i,H.word i∈T)
    (D : Finset Nat) (fee : Nat×Nat→Nat) : Scene (Nat×Nat) where
  labels:=2*D.card+1
  windows:=H.sparseWindows T bst has D
  sites:=H.sparseSites T
  date:=Prod.fst
  key:=fun u=>color D u.2
  volume:=fun _=>1
  partner:=fee
  live:=fun z _=>color_live D z.2
  seen:=by
    intro t j
    constructor
    · rintro ⟨ht,y,hy,eq⟩
      exact ⟨(t,y),H.sparseSites_mem.2 ⟨ht,hy⟩,rfl,eq⟩
    · rintro ⟨⟨s,y⟩,m,rfl,eq⟩
      obtain ⟨ht,hit⟩:=H.sparseSites_mem.1 m
      exact ⟨ht,y,hit,eq⟩

#print axioms sparseScene
end
end SplayLaminar.Preorder.Execution
