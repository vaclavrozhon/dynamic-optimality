import SplaySplit.PerturbedDatedBranch

/-! Construct dated perturbed lineages by actual successful rotation plans.
Both genuine daughters inherit the same literal path-clock update. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace BranchTrace
variable {n : Nat} (H : BranchTrace n)

def snoc (x : Nat) (p : Packing Nat) (next : BinaryTree Nat)
    (present : x ∈ H.tree (Fin.last n))
    (path : p.frames = (descend (H.tree (Fin.last n)) x).2)
    (split : ∃ l r, p.finish (H.tree (Fin.last n)) x = .node x l r ∧ (next = l ∨ next = r)) :
    BranchTrace (n+1) where
  tree := Fin.lastCases next H.tree
  query := Fin.lastCases x H.query
  packing := Fin.lastCases p H.packing
  initial_bst := by
    change ((Fin.lastCases (motive := fun _ : Fin (n+2) => BinaryTree Nat) next H.tree)
      (0 : Fin (n+1)).castSucc).IsBST
    simpa only [Fin.lastCases_castSucc] using H.initial_bst
  present := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using present
    · simpa only [Fin.lastCases_castSucc] using H.present j
  path := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using path
    · simpa only [Fin.lastCases_castSucc] using H.path j
  split := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.succ_last,Fin.lastCases_last,Fin.lastCases_castSucc] using split
    · simpa only [←Fin.castSucc_succ,Fin.lastCases_castSucc] using H.split j

@[simp] theorem snoc_tree_old (x : Nat) (p : Packing Nat) (next : BinaryTree Nat)
    (has path split) (s : Fin (n+1)) : (H.snoc x p next has path split).tree s.castSucc = H.tree s := by
  simp only [snoc,Fin.lastCases_castSucc]

@[simp] theorem snoc_tree_last (x : Nat) (p : Packing Nat) (next : BinaryTree Nat)
    (has path split) : (H.snoc x p next has path split).tree (Fin.last (n+1)) = next := by
  simp only [snoc,Fin.lastCases_last]

@[simp] theorem snoc_query_old (x : Nat) (p : Packing Nat) (next : BinaryTree Nat)
    (has path split) (i : Fin n) : (H.snoc x p next has path split).query i.castSucc = H.query i := by
  simp only [snoc,Fin.lastCases_castSucc]

@[simp] theorem snoc_query_last (x : Nat) (p : Packing Nat) (next : BinaryTree Nat)
    (has path split) : (H.snoc x p next has path split).query (Fin.last n) = x := by
  simp only [snoc,Fin.lastCases_last]

@[simp] theorem snoc_packing_old (x : Nat) (p : Packing Nat) (next : BinaryTree Nat)
    (has path split) (i : Fin n) : (H.snoc x p next has path split).packing i.castSucc = H.packing i := by
  simp only [snoc,Fin.lastCases_castSucc]

@[simp] theorem snoc_packing_last (x : Nat) (p : Packing Nat) (next : BinaryTree Nat)
    (has path split) : (H.snoc x p next has path split).packing (Fin.last n) = p := by
  simp only [snoc,Fin.lastCases_last]

end BranchTrace

namespace DatedBranch
variable {n : Nat} (A : DatedBranch n)

def root (P : BinaryTree Nat) (bst : P.IsBST) : DatedBranch 0 where
  toBranchTrace := {
    tree := fun _ => P
    query := Fin.elim0
    packing := Fin.elim0
    initial_bst := bst
    present := fun i => Fin.elim0 i
    path := fun i => Fin.elim0 i
    split := fun i => Fin.elim0 i }
  when := Fin.elim0
  positive := fun i => Fin.elim0 i
  clock := fun _ => Date.initial P
  flag := fun _ _ => false
  initial_clock := rfl
  initial_flag := rfl
  clock_step := fun i => Fin.elim0 i
  flag_step := fun i => Fin.elim0 i
  valid := fun _ => Date.initial_valid bst

def nextFlag (x : Nat) (p : Packing Nat) (y : Nat) : Bool :=
  paintFlag (A.flag (Fin.last n)) p (A.tree (Fin.last n)) x y

def snoc (x date : Nat) (p : Packing Nat) (next : BinaryTree Nat) (datePos : 0 < date)
    (fresh : Date.Cold (A.clock (Fin.last n)) (date : Int) (A.tree (Fin.last n)))
    (has : x ∈ A.tree (Fin.last n))
    (path : p.frames = (descend (A.tree (Fin.last n)) x).2)
    (split : ∃ l r, p.finish (A.tree (Fin.last n)) x = .node x l r ∧ (next = l ∨ next = r)) :
    DatedBranch (n+1) where
  toBranchTrace := A.toBranchTrace.snoc x p next has path split
  when := Fin.lastCases date A.when
  positive := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using datePos
    · simpa only [Fin.lastCases_castSucc] using A.positive j
  clock := Fin.lastCases (Date.paint (A.clock (Fin.last n)) (date : Int) (A.tree (Fin.last n)) x) A.clock
  flag := Fin.lastCases (A.nextFlag x p) A.flag
  initial_clock := by
    rw [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl]
    simpa only [Fin.lastCases_castSucc,BranchTrace.snoc_tree_old] using A.initial_clock
  initial_flag := by
    rw [show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl]
    simpa only [Fin.lastCases_castSucc] using A.initial_flag
  clock_step := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last,Fin.lastCases_last,Fin.lastCases_castSucc,
        BranchTrace.snoc_tree_old,BranchTrace.snoc_query_last]
    · simpa only [←Fin.castSucc_succ,Fin.lastCases_castSucc,
        BranchTrace.snoc_tree_old,BranchTrace.snoc_query_old] using A.clock_step j
  flag_step := by
    intro i y
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.succ_last,Fin.lastCases_last,Fin.lastCases_castSucc,nextFlag,
        BranchTrace.snoc_tree_old,BranchTrace.snoc_query_last,BranchTrace.snoc_packing_last]
    · simpa only [←Fin.castSucc_succ,Fin.lastCases_castSucc,
        BranchTrace.snoc_tree_old,BranchTrace.snoc_query_old,BranchTrace.snoc_packing_old] using A.flag_step j y
  valid := by
    intro s
    refine Fin.lastCases ?_ (fun j => ?_) s
    · simp only [Fin.lastCases_last,BranchTrace.snoc_tree_last]
      have post := p.row_valid path (A.bst (Fin.last n)) has fresh (A.valid (Fin.last n))
      obtain ⟨l,r,shape,chosen⟩ := split
      rw [shape] at post
      rcases chosen with left | right
      · rw [left]; exact post.2.2.1
      · rw [right]; exact post.2.2.2
    · simpa only [Fin.lastCases_castSucc,BranchTrace.snoc_tree_old] using A.valid j

end DatedBranch
end
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.BranchTrace.snoc
#print axioms SplaySplit.Perturbed.DatedBranch.root
#print axioms SplaySplit.Perturbed.DatedBranch.snoc
