import Geometry.GreedyStaticFootprint

/-! The original records of the actual depth boundary are precisely the
usual binary-search ancestor path, including the requested key. -/
namespace DequeGeometry.SearchTree
open GreedyStatic
noncomputable section

def searchPath : SearchTree→Int→List Int
  | .empty,_=>[]
  | .node l k r,x=>k::(if x=k then [] else if x<k then searchPath l x else searchPath r x)

def top (t : SearchTree) (base : Int) (y : Int) := base-(t.depth y : Int)

private theorem children_ord {l r : SearchTree} {k : Int} (o : (node l k r).Ordered) :
    l.Ordered ∧ r.Ordered ∧ (∀z∈l.inorder,z<k) ∧ (∀z∈r.inorder,k<z) := by
  obtain ⟨L,rest,lt⟩:=List.pairwise_append.mp o
  obtain ⟨gt,R⟩:=List.pairwise_cons.mp rest
  exact ⟨L,R,fun z zm=>lt z zm k (by simp),gt⟩

private theorem onLeft {l r : SearchTree} {k x y : Int} (o : (node l k r).Ordered)
    (xk : x<k) (yk : y<k) (base : Int) :
    Mark (fun z=>z∈(node l k r).inorder) ((node l k r).top base) x y ↔
      Mark (fun z=>z∈l.inorder) (l.top (base-1)) x y := by
  obtain ⟨_,_,left,right⟩:=children_ord o
  have region {z : Int} (zk : z<k) : z∈(node l k r).inorder ↔ z∈l.inorder := by
    simp only [inorder,List.mem_append,List.mem_cons]
    constructor
    · rintro (yes|rfl|bad)
      · exact yes
      · omega
      · have:=right z bad;omega
    · exact Or.inl
  have old {z : Int} (zk : z<k) :
      (node l k r).top base z = l.top (base-1) z :=by
    have ne : z≠k:=by omega
    simp [top,depth,ne,zk]; omega
  rw [show Mark _ _ x y ↔ _ from Iff.rfl]
  constructor
  · intro h
    refine ⟨(region yk).mp h.1,fun w wm span ny=>?_⟩
    have wk:=left w wm
    have v:=h.2 _ ((region wk).mpr wm) span ny
    simpa only [old wk,old yk] using v
  · intro h
    refine ⟨(region yk).mpr h.1,fun w wm span ny=>?_⟩
    have wk : w<k:=by unfold Between at span;omega
    rw [old wk,old yk]
    exact h.2 _ ((region wk).mp wm) span ny

private theorem onRight {l r : SearchTree} {k x y : Int} (o : (node l k r).Ordered)
    (kx : k<x) (ky : k<y) (base : Int) :
    Mark (fun z=>z∈(node l k r).inorder) ((node l k r).top base) x y ↔
      Mark (fun z=>z∈r.inorder) (r.top (base-1)) x y := by
  obtain ⟨_,_,left,right⟩:=children_ord o
  have region {z : Int} (kz : k<z) : z∈(node l k r).inorder ↔ z∈r.inorder := by
    simp only [inorder,List.mem_append,List.mem_cons]
    constructor
    · rintro (bad|rfl|yes)
      · have:=left z bad;omega
      · omega
      · exact yes
    · exact fun mem=>.inr (.inr mem)
  have old {z : Int} (kz : k<z) :
      (node l k r).top base z = r.top (base-1) z :=by
    have ne : z≠k:=by omega
    have no : ¬z<k:=by omega
    simp [top,depth,ne,no]; omega
  constructor
  · intro h
    refine ⟨(region ky).mp h.1,fun w wm span ny=>?_⟩
    have kw:=right w wm
    have v:=h.2 _ ((region kw).mpr wm) span ny
    simpa only [old kw,old ky] using v
  · intro h
    refine ⟨(region ky).mpr h.1,fun w wm span ny=>?_⟩
    have kw : k<w:=by unfold Between at span;omega
    rw [old kw,old ky]
    exact h.2 _ ((region kw).mp wm) span ny

theorem path_inorder (t : SearchTree) (x y : Int) (mem : y∈t.searchPath x) : y∈t.inorder := by
  induction t with
  | empty=>simp [searchPath] at mem
  | node l k r il ir=>
    simp only [searchPath,List.mem_cons] at mem
    rcases mem with eq|rest
    · simp [inorder,eq]
    · by_cases hit : x=k
      · simp [hit] at rest
      by_cases low : x<k
      · exact List.mem_append_left _ (il (by simpa [hit,low] using rest))
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ir (by simpa [hit,low] using rest)))

theorem root_strict {l r : SearchTree} {k y : Int} (base : Int) (ne : y≠k) :
    (node l k r).top base y < (node l k r).top base k := by
  by_cases less : y<k <;> simp [top,depth,ne,less] <;> omega

theorem mark_iff_path (t : SearchTree) (order : t.Ordered) (base x y : Int) (input : x∈t.inorder) :
    Mark (fun z=>z∈t.inorder) (t.top base) x y ↔ y∈t.searchPath x := by
  induction t generalizing base with
  | empty=>simp [inorder] at input
  | node l k r il ir=>
    have O:=children_ord order
    have node : k∈(SearchTree.node l k r).inorder :=by simp [inorder]
    by_cases same : y=k
    · subst y
      exact iff_of_true ⟨node,fun z _ _ ne=>root_strict base ne⟩ (by simp [searchPath])
    have no (span : Between x y k) : ¬Mark (fun z=>z∈(SearchTree.node l k r).inorder)
        ((SearchTree.node l k r).top base) x y:=by
      intro hit
      have a:=hit.2 k node span (Ne.symm same)
      have b:=root_strict (l:=l) (r:=r) base same
      omega
    by_cases root : x=k
    · subst x
      simp [searchPath,same,no (between_left ..)]
    by_cases left : x<k
    · have xm : x∈l.inorder:=by
        rcases List.mem_append.mp input with m|m
        · exact m
        · rcases List.mem_cons.mp m with eq|right
          · omega
          · have:=O.2.2.2 x right;omega
      simp only [searchPath,root,left,ite_false,ite_true,List.mem_cons,same,false_or]
      by_cases yl : y<k
      · exact (onLeft order left yl base).trans (il O.1 (base-1) xm)
      · have nep : y∉l.searchPath x:=fun m=>yl (O.2.2.1 y (l.path_inorder x y m))
        exact iff_of_false (no (by unfold Between;omega)) nep
    · have kx : k<x:=by omega
      have xm : x∈r.inorder:=by
        rcases List.mem_append.mp input with m|m
        · have:=O.2.2.1 x m;omega
        · rcases List.mem_cons.mp m with eq|yes
          · omega
          · exact yes
      simp only [searchPath,root,left,ite_false,List.mem_cons,same,false_or]
      by_cases yr : k<y
      · exact (onRight order kx yr base).trans (ir O.2.1 (base-1) xm)
      · have nep : y∉r.searchPath x:=fun m=>yr (O.2.2.2 y (r.path_inorder x y m))
        exact iff_of_false (no (by unfold Between;omega)) nep

theorem exact_static_paths (t : SearchTree) (order : t.Ordered) (base : Int)
    (w : Nat→Int) (n : Nat) (legal : ∀i,i<n→w i∈t.inorder) (y : Int) :
    Seen (fun z=>z∈t.inorder) (t.top base) base w n y ↔
      ∃i,i<n ∧ y∈t.searchPath (w i) := by
  rw [exact_support (fun z _=>by unfold top;omega)]
  constructor
  · rintro ⟨i,lt,m⟩;exact ⟨i,lt,(t.mark_iff_path order base _ _ (legal i lt)).mp m⟩
  · rintro ⟨i,lt,m⟩;exact ⟨i,lt,(t.mark_iff_path order base _ _ (legal i lt)).mpr m⟩

end
end DequeGeometry.SearchTree
