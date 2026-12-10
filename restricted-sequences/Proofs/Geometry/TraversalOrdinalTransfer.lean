import Geometry.TraversalForkRecurrence
import Geometry.TraversalGenExpansion
import Geometry.TraversalGenuine
import Geometry.BranchLinear

/-! The only analytic input here is a sparse first-row bound on literal
generalized split executions. The recurrence, expansion and small-fork
cases are derived for those executions, including inherited states. -/
namespace DequeSplit.ForkRecurrence
open DequeTraversal.DiagonalPrune DequeHeights DequePathSearch DequeGeometry

def Ceilings.translated (C : DequeSplit.Ceilings) (d : Nat) : DequeSplit.Ceilings :=
  ⟨fun p=>C.left (d+p),fun p=>C.right (d+p)⟩

theorem cost_translated (T : Tree) (C : DequeSplit.Ceilings) (xs : List Int) (d b : Nat)
    (dim : xs.length=T.size) :
    T.genCost (Ceilings.translated C d) xs b=T.genCost C xs (d+b) := by
  induction T generalizing xs b with
  | nil => rfl
  | node l s dir r ih jh =>
    obtain ⟨L,x,R,eq,nl,nr⟩ := DequeSplit.Fringe.Cut.dimensions xs l.size r.size (by simpa [Tree.size] using dim)
    subst xs
    rw [Tree.genCost_split _ _ _ _ _ _ _ _ _ nl,Tree.genCost_split _ _ _ _ _ _ _ _ _ nl]
    simp only [Ceilings.translated,Nat.add_assoc]
    have lstep := ih (scanBack s (min (C.left (d+(b+l.size))) x) L) b (by simpa [scanBack] using nl)
    have rstep := jh (DequeHeights.scanFrom s (min (C.right (d+(b+l.size))) x) R)
      (b+(l.size+1)) (by simpa using nr)
    simp only [Ceilings.translated] at lstep rstep
    rw [lstep,rstep]

private theorem admissible_row (fs : List Nat) (N : Nat) (r : List Nat) (fit : ∀k∈r,k<N) :
    contacts (BranchSpans.spans fs 0 N) r≤r.length := by
  induction r with
  | nil => simp
  | cons k tail ih =>
    let gs := BranchSpans.spans fs 0 N
    have h := contacts_append gs [k] tail
    have one := contacts_uniform gs k 1 [k] ((branchPolicy fs N).point k
      (fit k List.mem_cons_self)) (by intro j mem; have := List.mem_singleton.mp mem; omega)
    have right := ih (fun z m=>fit z (List.mem_cons_of_mem k m))
    simp only [List.singleton_append] at h
    change contacts gs (k::tail)≤tail.length+1
    change contacts gs tail≤tail.length at right
    simp only [List.cons_ne_nil,ite_false] at one
    omega

theorem incidence_le_raw (E : Instance) : E.inc≤E.tree.genCost E.C E.xs E.base := by
  apply sum_rows
  intro row m
  apply admissible_row
  intro k mk
  have bounds := GenProjection.rows_ranks E.C E.tree E.xs E.base E.dim row m k mk
  have := E.fit
  omega

def RawSeed (R : Rows) (D : Nat) := ∀ (T : Tree) (C : DequeSplit.Ceilings) (xs : List Int),
  xs.length=T.size → T.ordered → T.Fresh xs →
  T.genCost C xs 0≤D*(T.size+T.branchCount*R.row 0 T.branchCount)

def amp (D : Nat) := 2*cutPrice (Tree.runCoefficient+1)+2*D+1

theorem start_of_seed (R : Rows) (D : Nat) (seed : RawSeed R D) (E : Instance) :
    E.inc ≤ D*(E.tree.size+E.tree.branchCount*R.row 0 E.tree.branchCount) := by
  have h := seed E.tree (Ceilings.translated E.C E.base) E.xs E.dim E.ordered E.fresh
  rw [cost_translated _ _ _ _ _ E.dim,Nat.add_zero] at h
  exact Nat.le_trans (incidence_le_raw E) h

theorem small_of_seed (R : Rows) (D : Nat) (seed : RawSeed R D)
    (base : ∀d,d≤4→R.row 0 d≤1) (E : Instance) (few : E.tree.branchCount≤4) :
    E.inc≤amp D*E.tree.size := by
  have h := start_of_seed R D seed E
  have bs : E.tree.branchCount≤E.tree.size := by
    induction E.tree with
    | nil => simp [Tree.branchCount,Tree.size]
    | node l s dir r ih jh =>
      simp only [Tree.branchCount,Tree.size];split <;> omega
  have row := Nat.mul_le_mul bs (base _ few)
  rw [Nat.mul_one] at row
  have tot : E.tree.size+E.tree.branchCount*R.row 0 E.tree.branchCount≤2*E.tree.size := by omega
  have up : 2*D≤amp D := by dsimp [amp]; omega
  calc
    _ ≤ D*(2*E.tree.size) := Nat.le_trans h (Nat.mul_le_mul_left D tot)
    _ = (2*D)*E.tree.size := by rw [Nat.mul_left_comm,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ up

theorem raw_all_levels (R : Rows) (D : Nat) (dp : 1≤D) (seed : RawSeed R D)
    (base : ∀d,d≤4→R.row 0 d≤1) (j : Nat) (T : Tree) (C : DequeSplit.Ceilings)
    (xs : List Int) (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs) :
    T.genCost C xs 0 ≤ (Tree.runCoefficient+1)*(1+D)*amp D^j*
      (T.size+T.branchCount*R.row j T.branchCount) := by
  let K := Tree.runCoefficient+1
  let E := direct T xs C dim ord fresh
  have ap : 1≤amp D := by simp [amp]
  have price : 2*cutPrice K≤amp D := by dsimp [amp,K]; omega
  have h := physical_uniform K D (amp D) gen_partition_expansion R dp ap price
    (small_of_seed R D seed base) (start_of_seed R D seed) j E
  have ex := gen_partition_expansion T C xs dim ord fresh
  change T.genCost C xs 0≤K*(T.size+E.inc) at ex
  change E.inc ≤ D*amp D^j*(T.size+T.branchCount*R.row j T.branchCount) at h
  let n := T.size+T.branchCount*R.row j T.branchCount
  have unit : 1≤amp D^j := Nat.pow_pos ap
  have small : T.size≤amp D^j*n := Nat.le_trans (show T.size≤n by dsimp [n];omega) (by simpa using Nat.mul_le_mul_right n unit)
  change T.genCost C xs 0 ≤ K*(1+D)*amp D^j*n
  have sum : T.size+E.inc≤amp D^j*n+D*amp D^j*n := by
    change E.inc≤D*amp D^j*n at h;omega
  calc
    _ ≤ K*(amp D^j*n+D*amp D^j*n) := Nat.le_trans ex (Nat.mul_le_mul_left _ sum)
    _ = _ := by simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]

theorem raw_diagonal (R : Rows) (D : Nat) (dp : 1≤D) (seed : RawSeed R D)
    (base : ∀d,d≤4→R.row 0 d≤1) (level : Nat→Nat)
    (atLevel : ∀d,R.row (level d) d≤2) (T : Tree) (C : DequeSplit.Ceilings)
    (xs : List Int) (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs) :
    T.genCost C xs 0 ≤ (Tree.runCoefficient+1)*(1+3*D)*amp D^(level T.branchCount)*T.size := by
  let K := Tree.runCoefficient+1
  let E := direct T xs C dim ord fresh
  have ap : 1≤amp D := by simp [amp]
  have price : 2*cutPrice K≤amp D := by dsimp [amp,K]; omega
  have h := physical_diagonal K D (amp D) gen_partition_expansion R dp ap price
    (small_of_seed R D seed base) (start_of_seed R D seed) level atLevel E
  have ex := gen_partition_expansion T C xs dim ord fresh
  change T.genCost C xs 0≤K*(T.size+E.inc) at ex
  let power := amp D^(level T.branchCount)
  change E.inc≤3*D*power*T.size at h
  have unit : 1≤power := Nat.pow_pos ap
  have old : T.size≤power*T.size := by simpa using Nat.mul_le_mul_right T.size unit
  have total : T.size+E.inc≤power*T.size+3*D*power*T.size := by omega
  calc
    _ ≤ K*(power*T.size+3*D*power*T.size) := Nat.le_trans ex (Nat.mul_le_mul_left _ total)
    _ = _ := by change _=K*(1+3*D)*power*T.size; simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]

theorem preorder_diagonal (R : Rows) (D : Nat) (dp : 1≤D) (seed : RawSeed R D)
    (base : ∀d,d≤4→R.row 0 d≤1) (level : Nat→Nat) (atLevel : ∀d,R.row (level d) d≤2)
    (T : Tree) (t : Int) (xs : List Int) (dim : xs.length=T.size) (old : Below t xs) :
    searchCost t xs (T.preorder 0) ≤
      (Tree.runCoefficient+1)*(1+3*D)*amp D^(level T.branchCount)*T.size+3*T.size := by
  obtain ⟨C,eq⟩ := (T.label t).genuine_cost xs 0
  have h := raw_diagonal R D dp seed base level atLevel (T.label t) C xs (by simpa using dim)
    (T.label_ordered t) (T.label_fresh t xs old)
  rw [eq,Tree.label_size,Tree.label_branchCount] at h
  have top := (preorder_sandwich T t xs dim old).2
  omega

theorem history_diagonal (R : Rows) (D : Nat) (dp : 1≤D) (seed : RawSeed R D)
    (base : ∀d,d≤4→R.row 0 d≤1) (level : Nat→Nat) (atLevel : ∀d,R.row (level d) d≤2)
    {H : History} {keys : List Int} {n c : Nat} (T : Tree) (dim : keys.length=T.size)
    (run : HistoryRun H keys n (T.preorder 0) c) :
    c≤(Tree.runCoefficient+1)*(1+3*D)*amp D^(level T.branchCount)*T.size+3*T.size := by
  have old : Below (Int.ofNat (n+1)) (keys.map (value H n)) := by
    rintro v m; obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    have := latest_le H n x
    change (latest H n x : Int)<((n+1 : Nat):Int);omega
  have h := preorder_diagonal R D dp seed base level atLevel T _ _ (by simpa using dim) old
  rwa [run.cost_eq] at h

theorem actual_preorder_diagonal (R : Rows) (D : Nat) (dp : 1≤D) (seed : RawSeed R D)
    (base : ∀d,d≤4→R.row 0 d≤1) (level : Nat→Nat) (atLevel : ∀d,R.row (level d) d≤2)
    (start : SearchTree) (ord : start.Ordered) (T : Tree) (dim : start.inorder.length=T.size) :
    ∃G c,∃ps : List (Nat×Int), SamePast start.height start.initialHistory G ∧
      HistoryRun G start.inorder start.height (T.preorder 0) c ∧
      (∀j,start.height≤j→j≤start.height+T.size→Dictionary G j start.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧
      c≤(Tree.runCoefficient+1)*(1+3*D)*amp D^(level T.branchCount)*T.size+3*T.size ∧
      ∀j z,(j,z)∈ps ↔ start.height≤j ∧ j<start.height+T.size ∧ G.mark z j := by
  have valid : ∀i∈T.preorder 0,i<start.inorder.length := by
    intro i m;simpa [dim] using (T.preorder_range 0 i m).2
  obtain ⟨G,c,past,run,ds⟩ := realize_searches start.initialHistory start.height start.inorder
    (start.initial_dictionary ord) (T.preorder 0) valid
  obtain ⟨ps,nd,fee,pts⟩ := run.mark_cardinality
  exact ⟨G,c,ps,past,run,by simpa using ds,nd,fee,
    history_diagonal R D dp seed base level atLevel T dim run,by simpa using pts⟩

#print axioms actual_preorder_diagonal
end DequeSplit.ForkRecurrence
