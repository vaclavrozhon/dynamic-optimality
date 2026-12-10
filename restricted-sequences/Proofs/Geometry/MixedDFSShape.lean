import Geometry.PartialGreedyShape
import Geometry.MixedDFSPartialState
import Geometry.MixedDFSNames

namespace DequeSplit.Fringe.Cut
open BinaryTree SplayTree DequeSplit.Mixed

private theorem embed_mixed (stamp : Nat→Int) (preferred : Nat→Bool) (Q : BinaryTree Nat) (lo hi : Nat)
    (ord : Q.IsBST) (bounds : lo≤hi) (domain : ∀x∈Q.toKeyList,lo≤x ∧ x<hi) :
    (embedQuery stamp preferred Q lo hi).fine.size=hi-lo ∧
    (embedQuery stamp preferred Q lo hi).mixedWord lo=oriented Q preferred := by
  induction Q generalizing lo hi with
  | nil => simp [embedQuery,oriented];cases hi-lo <;> rfl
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
    simp only [embedQuery,fine,Tree.size,mixedWord,oriented,pivot,left.2,right.2,and_true,eq_self]
    omega

theorem realize_mixed (Q : BinaryTree Nat) (n : Nat) (ord : Q.IsBST)
    (range : ∀x∈Q.toKeyList,x<n) (stamp : Nat→Int) (preferred : Nat→Bool) :
    ∃F : Cut,F.fine.size=n ∧ F.high=queryShape stamp preferred Q ∧ F.mixedWord 0=oriented Q preferred := by
  have both:=embed_mixed stamp preferred Q 0 n ord (Nat.zero_le _) (fun x m=>⟨Nat.zero_le _,range x m⟩)
  exact ⟨_,by simpa using both.1,embed_high ..,both.2⟩

end DequeSplit.Fringe.Cut
#print axioms DequeSplit.Fringe.Cut.realize_mixed
