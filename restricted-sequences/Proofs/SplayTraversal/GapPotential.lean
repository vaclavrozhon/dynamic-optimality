import SplayTraversal.PhysicalGroups

/-! A path to the external gap just before b. The incoming bit is true
for a high name (rank ≥ b) and false for a low one. -/
namespace SplayTraversal.Physical.Gap
open SplayTree BinaryTree

def alternations (b : Nat) (p : Bool) : BinaryTree Nat→Nat
  | .nil => 0
  | .node k l r => if k<b then (if p then 1 else 0)+alternations b false r
    else (if p then 0 else 1)+alternations b true l

def mixed (b : Nat) : List (Frame Nat)→Nat
  | a::c::fs => (if (a.key<b ↔ c.key<b) then 0 else 1)+mixed b fs
  | _ => 0

def High (b : Nat) (t : BinaryTree Nat) := ∀k∈t,b≤k

@[simp] theorem high_node {b k : Nat} {l r : BinaryTree Nat} :
    High b (.node k l r) ↔ b≤k ∧ High b l ∧ High b r := by
  constructor
  · intro h
    exact ⟨h _ Mem.here,fun x m=>h x (Mem.left m),fun x m=>h x (Mem.right m)⟩
  · rintro ⟨h,hl,hr⟩ z zm
    rcases mem_node_iff.1 zm with eq|m|m
    · simpa only [eq] using h
    · exact hl _ m
    · exact hr _ m

theorem high_zero {b : Nat} {t : BinaryTree Nat} (h : High b t) : alternations b true t=0 := by
  induction t with
  | nil => rfl
  | node k l r il ir =>
    obtain ⟨khi,lh,_⟩:=high_node.1 h
    simp [alternations,Nat.not_lt_of_ge khi,il lh]

theorem change_input (b : Nat) (t : BinaryTree Nat) (u v : Bool) :
    alternations b u t ≤ alternations b v t+1 := by
  cases t with
  | nil => simp [alternations]
  | node k l r=> cases u <;> cases v <;> by_cases kl : k<b <;> simp [alternations,kl] <;> omega

end SplayTraversal.Physical.Gap
