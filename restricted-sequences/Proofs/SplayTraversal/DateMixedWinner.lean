import SplayTraversal.DateFirm

/-! The closest winner is a new firm vertex on any genuine deepest
opposite-direction pair. It is additional to all same-direction losers. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary

theorem mixed_deepest_bonus {h T v x f g fs} (bst : T.IsBST) (has : x∈T) (fresh : Cold h v T)
    (ok : Valid h T) (tape : (descend T x).2=f::g::fs) (mix : f.dir≠g.dir) :
    Firm (paint h v T x) (splay T x) f.key ∧ f.key∈visited T x ∧ f.key∉losses (descend T x).2 := by
  have atF : f∈(descend T x).2:=tape ▸ List.mem_cons_self
  have path:=visited_native bst has
  have seen : f.key∈visited T x := by
    rw [path];exact List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem atF))
  refine ⟨?_,seen,?_⟩
  · obtain ⟨a⟩:=after bst has fresh ok
    have fg:=a.frame f atF
    have shape:=a.shape
    rw [tape] at shape
    rcases f with ⟨df,k,u⟩;rcases g with ⟨dg,j,w⟩
    cases df <;> cases dg <;> try exact (mix rfl).elim
    · rw [shape]
      refine ⟨a.right,u,.right ?_,?_,?_⟩
      · simpa [assemble,groups,markPair,markSingle,place,oriented] using
          whole_in_fold .L (node k a.right u) (groups .L fs)
      · have top : paint h v T x k=v:=fg.top
        change Cold (paint h v T x) (paint h v T x k) _
        rw [top]
        exact a.baseR.1
      · have top : paint h v T x k=v:=fg.top
        change Cold (paint h v T x) (paint h v T x k) _
        rw [top]
        exact fg.off.1
    · rw [shape]
      refine ⟨u,a.left,.left ?_,?_,?_⟩
      · simpa [assemble,groups,markPair,markSingle,place,oriented] using
          whole_in_fold .R (node k u a.left) (groups .R fs)
      · have top : paint h v T x k=v:=fg.top
        change Cold (paint h v T x) (paint h v T x k) _
        rw [top]
        exact fg.off.1
      · have top : paint h v T x k=v:=fg.top
        change Cold (paint h v T x) (paint h v T x k) _
        rw [top]
        exact a.baseL.1
  · have nodup:=visited_nodup x bst
    rw [path,tape] at nodup
    have all:((f::g::fs).map Frame.key).Nodup := List.nodup_reverse.1 (List.nodup_append.1 nodup).1
    have first:= (List.nodup_cons.1 all).1
    rw [tape,losses,ite_eq_right mix]
    exact fun loss=>first (List.mem_cons_of_mem _ ((losses_sublist _).subset loss))

#print axioms mixed_deepest_bonus
end SplayTraversal.Physical.Date
