import Geometry.PartialGreedyReturn
import Splay.PublicPathTarget

/-! Exact realization of an arbitrary prescribed preorder on a subset of a
fixed dictionary. The padding occupies precisely the unused inorder slots;
its roots are never issued as requests. -/
namespace DequeSplit.Fringe.Cut
open BinaryTree SplayTree

def queryShape (stamp : Nat→Int) (preferred : Nat→Bool) : BinaryTree Nat → Tree
  | .nil => .nil
  | .node x l r => .node (queryShape stamp preferred l) (stamp x) (preferred x) (queryShape stamp preferred r)

private def paddingTree : Nat → Tree
  | 0 => .nil
  | k+1 => .node .nil 0 false (paddingTree k)

private theorem padding_size (k : Nat) : (paddingTree k).size=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [paddingTree,Tree.size,ih,Nat.add_comm]

def passiveGap : Nat → Cut
  | 0 => .empty
  | k+1 => .port .nil 0 false (paddingTree k)

@[simp] theorem gap_size (k : Nat) : (passiveGap k).fine.size=k := by
  cases k <;> simp [passiveGap,fine,Tree.size,padding_size,Nat.add_comm]

@[simp] theorem gap_high (k : Nat) : (passiveGap k).high=.nil := by cases k <;> rfl
@[simp] theorem gap_requests (k b : Nat) : (passiveGap k).requests b=[] := by cases k <;> rfl

def embedQuery (stamp : Nat→Int) (preferred : Nat→Bool) : BinaryTree Nat → Nat → Nat → Cut
  | .nil,lo,hi => passiveGap (hi-lo)
  | .node x l r,lo,hi => .node (embedQuery stamp preferred l lo x) (stamp x) (preferred x)
      (embedQuery stamp preferred r (x+1) hi)

@[simp] theorem embed_high (stamp : Nat→Int) (preferred : Nat→Bool) (Q : BinaryTree Nat) (lo hi : Nat) :
    (embedQuery stamp preferred Q lo hi).high=queryShape stamp preferred Q := by
  induction Q generalizing lo hi <;> simp_all [embedQuery,queryShape,high]

theorem embed_interval (stamp : Nat→Int) (preferred : Nat→Bool) (Q : BinaryTree Nat) (lo hi : Nat)
    (ord : Q.IsBST) (bounds : lo≤hi) (domain : ∀x∈Q.toKeyList,lo≤x ∧ x<hi) :
    (embedQuery stamp preferred Q lo hi).fine.size=hi-lo ∧
    (embedQuery stamp preferred Q lo hi).requests lo=SplayPath.preorder Q := by
  induction Q generalizing lo hi with
  | nil => simp [embedQuery,SplayPath.preorder]
  | node x l r il ir =>
    have sorted := (IsBST_iff_toKeyList_sorted _).mp ord
    have full : (l.toKeyList++x::r.toKeyList).Pairwise (·<·) := by simpa using sorted
    have around : ∀v∈l.toKeyList++x::r.toKeyList,lo≤v ∧ v<hi := by simpa using domain
    have middle:=around x (List.mem_append_right _ List.mem_cons_self)
    have left:=il lo x (BinaryTree.IsBST_left_of_IsBST ord) middle.1 (by
      intro z zm
      exact ⟨(around z (List.mem_append_left _ zm)).1,(List.pairwise_append.mp full).2.2 z zm x List.mem_cons_self⟩)
    have right:=ir (x+1) hi (BinaryTree.IsBST_right_of_IsBST ord) (by omega) (by
      intro z zm
      have zx:=(List.pairwise_cons.mp (List.pairwise_append.mp full).2.1).1 z zm
      exact ⟨by omega,(around z (List.mem_append_right _ (List.mem_cons_of_mem _ zm))).2⟩)
    have pivot : lo+(embedQuery stamp preferred l lo x).fine.size=x := by omega
    simp only [embedQuery,fine,Tree.size,requests,SplayPath.preorder,pivot,left.2,right.2,and_true,eq_self]
    omega

/-- Map a public BST on any subset of 0,...,n-1 to an exact partial split
execution. Requested vertices retain the desired timestamps and direction flags. -/
theorem realize_partial_preorder (Q : BinaryTree Nat) (n : Nat) (ord : Q.IsBST)
    (range : ∀x∈Q.toKeyList,x<n) (stamp : Nat→Int) (preferred : Nat→Bool) :
    ∃F : Cut,F.fine.size=n ∧ F.high=queryShape stamp preferred Q ∧ F.requests 0=SplayPath.preorder Q := by
  have both:=embed_interval stamp preferred Q 0 n ord (Nat.zero_le _) (fun x m=>⟨Nat.zero_le _,range x m⟩)
  exact ⟨_,by simpa using both.1,embed_high ..,both.2⟩

#print axioms realize_partial_preorder
end DequeSplit.Fringe.Cut
