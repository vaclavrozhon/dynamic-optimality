import Geometry.GroupPreferred
import Geometry.BranchBudget
import Geometry.RunSum
import Geometry.SplitOrdinary

/-! The Greedy split and ordinary preorder bounds in terms of the number
of branch vertices in the smaller branching subtree at each binary fork. -/
namespace DequeSplit
open DequeHeights DequeGeometry DequePathSearch

def branchCoefficient := (Tree.runCoefficient+1)*(1+2*coefficient)

theorem branch_split (T : Tree) (xs : List Int) (n : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs) :
    T.cost xs ≤ branchCoefficient*(T.size+T.branchSurplus) := by
  let gs := BranchSpans.spans (T.branchRanks 0) 0 T.size
  have src := group_bound (branchPolicy (T.branchRanks 0) T.size) T.heavyBranch xs 0 (by simpa using n)
    (by simp) (by simpa) (by simpa [Tree.Fresh] using fresh)
  have eq : T.heavyBranch.groupCost xs 0 gs=T.groupCost xs 0 gs := by simp [Tree.groupCost]
  change T.heavyBranch.groupCost xs 0 gs≤_ at src
  rw [eq] at src
  have cost := partition_expansion T xs n ord fresh
  change T.cost xs≤(Tree.runCoefficient+1)*(T.size+T.groupCost xs 0 gs) at cost
  have budget := Nat.mul_le_mul_left coefficient (T.branch_pieces 0)
  have upper : T.size+T.groupCost xs 0 gs ≤ (1+2*coefficient)*(T.size+T.branchSurplus) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm 2 coefficient,Nat.mul_assoc,Nat.mul_add 2]; omega
  have comp := Nat.mul_le_mul_left (Tree.runCoefficient+1) upper
  rw [branchCoefficient,Nat.mul_assoc]; omega

@[simp] theorem Tree.label_branchCount (T : Tree) (t : Int) : (T.label t).branchCount=T.branchCount := by
  induction T generalizing t <;> simp_all [Tree.label,Tree.branchCount]

@[simp] theorem Tree.label_branchSurplus (T : Tree) (t : Int) : (T.label t).branchSurplus=T.branchSurplus := by
  induction T generalizing t <;> simp_all [Tree.label,Tree.branchSurplus]

theorem branch_preorder (T : Tree) (t : Int) (xs : List Int) (n : xs.length=T.size) (old : Below t xs) :
    searchCost t xs (T.preorder 0)≤branchCoefficient*(T.size+T.branchSurplus)+3*T.size := by
  have h := branch_split (T.label t) xs (by simpa using n) (T.label_ordered t) (T.label_fresh t xs old)
  simp only [Tree.label_size,Tree.label_branchSurplus] at h
  have b := (preorder_sandwich T t xs n old).2
  omega

theorem historical_branch {H : History} {keys : List Int} {n c : Nat} (T : Tree)
    (len : keys.length=T.size) (run : HistoryRun H keys n (T.preorder 0) c) :
    c≤branchCoefficient*(T.size+T.branchSurplus)+3*T.size := by
  have old : Below (Int.ofNat (n+1)) (keys.map (value H n)) := by
    rintro v m; obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    have := latest_le H n x
    change (latest H n x : Int) < ((n+1 : Nat):Int); omega
  have h := branch_preorder T _ _ (by simpa using len) old
  rwa [run.cost_eq] at h

/-- Given both arbitrary physical initialization and input shape, realize the
true marked search history with the branch-sensitive cardinality guarantee. -/
theorem branch_from_tree (start : SearchTree) (ord : start.Ordered) (T : Tree)
    (len : start.inorder.length=T.size) :
    ∃G c,∃ps : List (Nat×Int), SamePast start.height start.initialHistory G ∧
      HistoryRun G start.inorder start.height (T.preorder 0) c ∧
      (∀j,start.height≤j→j≤start.height+T.size→Dictionary G j start.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧ c≤branchCoefficient*(T.size+T.branchSurplus)+3*T.size ∧
      ∀j z,(j,z)∈ps ↔ start.height≤j ∧ j<start.height+T.size ∧ G.mark z j := by
  have valid : ∀i∈T.preorder 0,i<start.inorder.length := by
    intro i m; simpa [len] using (T.preorder_range 0 i m).2
  obtain ⟨G,c,past,run,ds⟩ := realize_searches start.initialHistory start.height start.inorder
    (start.initial_dictionary ord) (T.preorder 0) valid
  obtain ⟨ps,nd,fee,pts⟩ := run.mark_cardinality
  exact ⟨G,c,ps,past,run,by simpa using ds,nd,fee,historical_branch T len run,by simpa using pts⟩

end DequeSplit
