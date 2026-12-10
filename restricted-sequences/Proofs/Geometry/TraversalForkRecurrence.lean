import Geometry.TraversalForkKernel
import Geometry.TraversalSizePrune
import Audits.TraversalDiagonalPrune

/-! Bundle each physically realizable split execution for a sparse
fork recurrence. The flags outside a current component are retained
so that its actual bottom charge can be used unchanged. -/
namespace DequeSplit.ForkRecurrence
open DequeTraversal.DiagonalPrune DequeSplit.Fringe DequeSplit.Fringe.Cut

structure Instance where
  tree : Tree
  xs : List Int
  C : Ceilings
  base : Nat
  N : Nat
  fs : List Nat
  dim : xs.length=tree.size
  fit : base+tree.size≤N
  ordered : tree.ordered
  fresh : tree.Fresh xs
  flags : Tree.restrict fs base (base+tree.size)=tree.branchRanks base

def Instance.inc (E : Instance) :=
  E.tree.genGroupCost E.C E.xs E.base (BranchSpans.spans E.fs 0 E.N)

def direct (T : Tree) (xs : List Int) (C : Ceilings) (dim : xs.length=T.size) (ord : T.ordered)
    (fresh : T.Fresh xs) : Instance where
  tree := T
  xs := xs
  C := C
  base := 0
  N := T.size
  fs := T.branchRanks 0
  dim := dim
  fit := by simp
  ordered := ord
  fresh := fresh
  flags := by
    apply List.filter_eq_self.mpr
    intro k mem
    exact decide_eq_true (T.branchRanks_range 0 k mem)

def Expansion (K : Nat) := ∀(T : Tree) (C : Ceilings) (xs : List Int), xs.length=T.size →
  T.ordered → T.Fresh xs → T.genCost C xs 0 ≤ K*(T.size+
    T.genGroupCost C xs 0 (BranchSpans.spans (T.branchRanks 0) 0 T.size))

private def fromWindow (E : Instance) (F : Cut) (fine : F.fine=E.tree)
    (w : {w : Window // w∈F.windows E.C E.xs E.base}) : Instance :=
  let v := window_valid F E.C E.xs E.base E.N E.fs (fine ▸ E.dim) (fine ▸ E.fit)
    (fine ▸ E.ordered) (fine ▸ E.fresh) (fine ▸ E.flags) w.1 w.2
  ⟨w.1.tree,w.1.xs,E.C,w.1.base,E.N,E.fs,v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩

def cutPrice (K : Nat) := 6*K+10

theorem physical_cut (K : Nat) (expand : Expansion K) (E : Instance) (t : Nat)
    (tpos : 1≤t) (heavy : t<E.tree.branchCount) :
    ∃(U : Instance) (B : List Instance),
      U.tree.size+total B (fun w=>w.tree.size)=E.tree.size ∧
      U.tree.branchCount*(t+1)≤E.tree.branchCount ∧
      total B (fun w=>w.tree.branchCount)≤E.tree.branchCount ∧
      (∀w∈B,w.tree.branchCount≤t) ∧
      E.inc ≤ total B Instance.inc + cutPrice K * (U.tree.size+E.tree.branchCount+U.inc) := by
  let F := retain t E.tree
  have fine : F.fine=E.tree := retain_fine t E.tree
  have dim := fine ▸ E.dim
  have ord := fine ▸ E.ordered
  have ff := fine ▸ E.fresh
  have ⟨C,bill⟩ := fork_atom_cut F E.C E.xs E.base E.N E.fs dim (fine ▸ E.fit) ord ff (fine ▸ E.flags)
  let hs := tops (F.parts E.xs)
  let state := tops (F.owned hs)
  have nd : hs.length=F.coarse.size := by
    simpa [hs,tops,sizes] using congrArg List.length (parts_spec dim).1
  have nh : state.length=F.high.size := by
    simpa [state,tops,sizes,owned_num] using congrArg List.length (owned_spec F hs nd).1
  have oh := high_ordered F (coarse_ordered F ord)
  have fh := high_fresh F hs nd (Fringe.Cut.coarse_fresh F E.xs dim ff)
  let U := direct F.high state C nh oh fh
  let W := F.windows E.C E.xs E.base
  let B := W.attach.map (fromWindow E F fine)
  have mass := windows_budget F E.C E.xs E.base (BranchSpans.spans E.fs 0 E.N)
  have eqSizes : total B (fun w=>w.tree.size)=(W.map fun w=>w.tree.size).sum := by
    simp [B,total,fromWindow,Function.comp_def]
  have eqCounts : total B (fun w=>w.tree.branchCount)=(W.map fun w=>w.tree.branchCount).sum := by
    simp [B,total,fromWindow,Function.comp_def]
  have eqFees : total B Instance.inc=(W.map (fun w=>w.tree.genGroupCost E.C w.xs w.base
    (BranchSpans.spans E.fs 0 E.N))).sum := by simp [B,total,fromWindow,Instance.inc,Function.comp_def]
  refine ⟨U,B,?_,high_fork_charge t E.tree,?_,?_,?_⟩
  · rw [eqSizes]
    rw [←fine]
    exact (Nat.add_comm _ _).trans mass.1
  · rw [eqCounts,←fine]
    exact mass.2.1
  · intro w mem
    obtain ⟨⟨w,hw⟩,_,rfl⟩ := List.mem_map.mp mem
    exact terminal_small t E.tree E.C E.xs E.base w hw
  · have charge := expand F.high C state nh oh fh
    change F.high.genCost C state 0≤K*(U.tree.size+U.inc) at charge
    have upper := Nat.mul_le_mul_left 6 charge
    have bounds := ports_le F
    have unit := sat_le F
    change F.ports≤2*U.tree.size+F.satellite at bounds
    rw [fine] at bill
    change E.inc ≤ (W.map (fun w=>w.tree.genGroupCost E.C w.xs w.base (BranchSpans.spans E.fs 0 E.N))).sum+
      6*F.high.genCost C state 0+2*U.tree.size+4*F.ports+4*E.tree.branchCount at bill
    rw [eqFees]
    simp only [cutPrice,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at upper ⊢
    omega

def physicalCosts (K : Nat) (expand : Expansion K) : Costs Instance where
  size E := E.tree.size
  forks E := E.tree.branchCount
  inc := Instance.inc
  price := cutPrice K
  cut x t := physical_cut K expand x t

private theorem forks_size (T : Tree) : T.branchCount≤T.size := by
  induction T with
  | nil => simp [Tree.branchCount,Tree.size]
  | node l s d r ih jh =>
    simp only [Tree.branchCount,Tree.size]
    split <;> omega

theorem physical_uniform (K C A : Nat) (expand : Expansion K) (R : Rows)
    (cp : 1≤C) (ap : 1≤A) (price : 2*cutPrice K≤A)
    (small : ∀E : Instance,E.tree.branchCount≤4 → E.inc ≤ A*E.tree.size)
    (start : ∀E : Instance,E.inc ≤ C*(E.tree.size+E.tree.branchCount*R.row 0 E.tree.branchCount))
    (j : Nat) (E : Instance) :
    E.inc ≤ (C*A^j)*(E.tree.size+E.tree.branchCount*R.row j E.tree.branchCount) :=
  uniform (physicalCosts K expand) R C A cp ap price small start j E

theorem physical_diagonal (K C A : Nat) (expand : Expansion K) (R : Rows)
    (cp : 1≤C) (ap : 1≤A) (price : 2*cutPrice K≤A)
    (small : ∀E : Instance,E.tree.branchCount≤4 → E.inc ≤ A*E.tree.size)
    (start : ∀E : Instance,E.inc ≤ C*(E.tree.size+E.tree.branchCount*R.row 0 E.tree.branchCount))
    (level : Nat→Nat) (atLevel : ∀d,R.row (level d) d≤2) (E : Instance) :
    E.inc ≤ 3*C*A^(level E.tree.branchCount)*E.tree.size :=
  diagonal (physicalCosts K expand) R C A
    (physical_uniform K C A expand R cp ap price small start) level atLevel
    (fun x => forks_size x.tree) E

#print axioms physical_cut
end DequeSplit.ForkRecurrence
