import Geometry.TraversalAtomCut

/-! Sparse physical accounting for the atom cut. Every terminal profile
keeps the actual lower thresholds, incoming heights, and global rank
coordinates. Only retained owners and genuine forks enter the cut fee. -/
namespace DequeSplit.Fringe.Cut
open DequeHeights DequeSplit

structure Window where
  tree : Tree
  xs : List Int
  base : Nat

def windows : Cut → Ceilings → List Int → Nat → List Window
  | .empty,_,_,_ => []
  | .port l s d r,_,xs,b => [⟨.node l s d r,xs,b⟩]
  | .node l s _ r,C,xs,b =>
    let p := b+l.fine.size
    let x := (xs.drop l.fine.size).headD 0
    let ls := scanBack s (min (C.left p) x) (xs.take l.fine.size)
    let rs := scanFrom s (min (C.right p) x) (xs.drop (l.fine.size+1))
    l.windows C ls b ++ r.windows C rs (p+1)

theorem windows_node (l r : Cut) (s x : Int) (d : Bool) (C : Ceilings)
    (L R : List Int) (b : Nat) (n : L.length=l.fine.size) :
    (node l s d r).windows C (L++x::R) b =
    let p := b+l.fine.size
    l.windows C (scanBack s (min (C.left p) x) L) b ++
    r.windows C (scanFrom s (min (C.right p) x) R) (p+1) := by simp [windows,←n]

theorem windows_budget (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) (gs : List Span) :
    let W := F.windows C xs b
    ((W.map fun w=>w.tree.size).sum+F.high.size=F.fine.size) ∧
    (W.map (fun w=>w.tree.branchCount)).sum≤F.fine.branchCount ∧
    (W.map (fun w=>w.tree.genGroupCost C w.xs w.base gs)).sum=F.atomInside C xs b gs := by
  induction F generalizing xs b with
  | empty => simp [windows,high,fine,atomInside,Tree.size,Tree.branchCount]
  | port => simp [windows,high,fine,atomInside,Tree.size]
  | node l s d r ih jh =>
    dsimp only
    unfold windows atomInside
    simp only [List.map_append,List.sum_append,high,fine,Tree.size,Tree.branchCount]
    have a := ih (scanBack s (min (C.left (b+l.fine.size)) ((xs.drop l.fine.size).headD 0))
      (xs.take l.fine.size)) b
    have e := jh (scanFrom s (min (C.right (b+l.fine.size)) ((xs.drop l.fine.size).headD 0))
      (xs.drop (l.fine.size+1))) (b+l.fine.size+1)
    dsimp only at a e
    omega

theorem child_flags (fs : List Nat) (l r : Tree) (s : Int) (d : Bool) (b : Nat)
    (valid : Tree.restrict fs b (b+(Tree.node l s d r).size)=(Tree.node l s d r).branchRanks b) :
    Tree.restrict fs b (b+l.size)=l.branchRanks b ∧
    Tree.restrict fs (b+l.size+1) (b+l.size+1+r.size)=r.branchRanks (b+l.size+1) := by
  have ⟨lo,hi⟩ := Tree.subtree_restrictions l r s d b
  rw [← valid,Tree.inner_restriction fs (by omega) (by simp [Tree.size]; omega)] at lo
  rw [← valid,Tree.inner_restriction fs (by omega) (by simp [Tree.size]; omega)] at hi
  exact ⟨lo,hi⟩

theorem window_valid (F : Cut) (C : Ceilings) (xs : List Int) (b N : Nat) (fs : List Nat)
    (dim : xs.length=F.fine.size) (loc : b+F.fine.size≤N) (ord : F.fine.ordered)
    (fresh : F.fine.Fresh xs) (flags : Tree.restrict fs b (b+F.fine.size)=F.fine.branchRanks b) :
    ∀w∈F.windows C xs b,w.xs.length=w.tree.size ∧ w.base+w.tree.size≤N ∧ w.tree.ordered ∧
      w.tree.Fresh w.xs ∧ Tree.restrict fs w.base (w.base+w.tree.size)=w.tree.branchRanks w.base := by
  induction F generalizing xs b with
  | empty => simp [windows]
  | port => simpa [windows,fine] using And.intro dim ⟨loc,ord,fresh,flags⟩
  | node l s d r ih jh =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions xs _ _ dim
    have fin : b+(l.fine.size+1+r.fine.size)≤N := loc
    obtain ⟨fl,fr⟩ := child_flags fs l.fine r.fine s d b flags
    have old := fresh s (by simp [fine,Tree.times])
    have lvalid := ih (scanBack s (min (C.left (b+l.fine.size)) x) L) b (by simpa [scanBack] using nl)
      (by omega) ord.2.1 (after_fresh_back (fun v m=>old v (by simp [m]))
        (fun t m=>ord.1 t (List.mem_append_left _ m))) fl
    have rvalid := jh (scanFrom s (min (C.right (b+l.fine.size)) x) R) (b+l.fine.size+1)
      (by simpa using nr) (by omega) ord.2.2 (after_fresh (fun v m=>old v (by simp [m]))
        (fun t m=>ord.1 t (List.mem_append_right _ m))) fr
    rw [windows_node _ _ _ _ _ _ _ _ _ nl]
    intro w mem
    exact (List.mem_append.mp mem).elim (lvalid w) (rvalid w)

theorem terminal_small (t : Nat) (T : Tree) (C : Ceilings) (xs : List Int) (b : Nat) :
    ∀w∈(retain t T).windows C xs b,w.tree.branchCount≤t := by
  induction T generalizing xs b with
  | nil => simp [retain,windows]
  | node l s d r ih jh =>
    by_cases heavy : t < (Tree.node l s d r).branchCount
    · simp only [retain,heavy,ite_true,windows]
      intro w hw
      exact (List.mem_append.mp hw).elim (ih _ _ w) (jh _ _ w)
    · simpa only [retain,heavy,ite_false,windows,List.mem_singleton,forall_eq] using Nat.le_of_not_gt heavy

theorem tiles_sparse (F : Cut) (fs : List Nat) (b : Nat)
    (flags : Tree.restrict fs b (b+F.fine.size)=F.fine.branchRanks b) :
    (F.tileWidths (BranchSpans.widths fs) b).flatten.length ≤
      F.high.size + F.ports + 2*F.fine.branchCount := by
  induction F generalizing b with
  | empty => simp [tileWidths,high,fine,ports,Tree.size,Tree.branchCount]
  | port l s d r =>
    let T := Tree.node l s d r
    have nr : BranchSpans.count fs b T.size=T.branchCount := by
      have h := congrArg List.length flags
      exact h.trans (T.branchRanks_length b)
    have h := BranchSpans.spans_length fs b T.size
    rw [nr] at h
    simpa [tileWidths,high,fine,ports,Tree.size,BranchSpans.widths,T,Nat.add_comm] using h
  | node l s d r ih jh =>
    have ⟨fl,fr⟩ := child_flags fs l.fine r.fine s d b flags
    have a := ih b fl
    have e := jh (b+l.fine.size+1) fr
    simp only [tileWidths,List.flatten_append,List.flatten_cons,List.cons_append,List.nil_append,
      List.length_append,List.length_cons,high,ports,fine,Tree.size,Tree.branchCount]
    omega

theorem tileBank_sparse (F : Cut) (fs : List Nat) (b N : Nat) (xs : List Int) (dim : xs.length=F.fine.size)
    (flags : Tree.restrict fs b (b+F.fine.size)=F.fine.branchRanks b) :
    F.tileBank (BranchSpans.widths fs) b xs ≤ 2*(F.high.size+F.ports+2*F.fine.branchCount) := by
  let d := F.tiles (BranchSpans.widths fs) b xs
  have count := congrArg (fun z : List (List Nat) => z.flatten.length) (tiles_spec (branchPolicy fs N) F b xs dim).1
  change (tierSizes d).flatten.length=_ at count
  have c : (DequeSplit.coarse d).flatten.length≤F.high.size+F.ports+2*F.fine.branchCount := by
    rw [coarse_flat_tiers]
    change (d.flatten.map top).length≤_
    rw [List.length_map,←pieces_length d,count]
    exact tiles_sparse F fs b flags
  exact Nat.le_trans (bank_le _) (Nat.mul_le_mul_left 2 c)

/-- The physical inequality with coefficient one on the actual list of
hanging subtree incidence costs, for arbitrary inherited weak profiles
and independent ray cutoffs, in the original absolute coordinates. -/
theorem fork_atom_cut (F : Cut) (C : Ceilings) (xs : List Int) (b N : Nat) (fs : List Nat)
    (dim : xs.length=F.fine.size) (loc : b+F.fine.size≤N) (ord : F.fine.ordered)
    (fresh : F.fine.Fresh xs) (flags : Tree.restrict fs b (b+F.fine.size)=F.fine.branchRanks b) :
    let gs := BranchSpans.spans fs 0 N
    let W := F.windows C xs b
    ∃E : Ceilings,F.fine.genGroupCost C xs b gs ≤
      (W.map (fun w=>w.tree.genGroupCost C w.xs w.base gs)).sum+
      6*F.high.genCost E (tops (F.owned (tops (F.parts xs)))) 0+
      2*F.high.size+4*F.ports+4*F.fine.branchCount := by
  obtain ⟨E,z⟩ := atom_cut_high (branchPolicy fs N) F C xs b 0 dim loc ord fresh
  have count := tileBank_sparse F fs b N xs dim flags
  have inside := (windows_budget F C xs b (BranchSpans.spans fs 0 N)).2.2
  exact ⟨E,by omega⟩

#print axioms fork_atom_cut
end DequeSplit.Fringe.Cut
