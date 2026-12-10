import TraversalOrdinal.MixedPrefix
import Geometry.IntervalPhaseLocal

namespace GreedyTraversal.MixedDFS
open BinaryTree SplayTree DequeSplit DequeSplit.Mixed DequeSplit.Fringe
open DequeGeometry DequePathSearch DequeSplit.IntervalPhases
noncomputable section
variable {α:Type} [LinearOrder α]

theorem prefix_local (Q:BinaryTree α) (bst:Q.IsBST) (d:α→Bool) (k:Nat)
    (ks:List α) (ord:ks.Pairwise (·<·)) (legal:∀x∈(oriented Q d).take k,x∈ks) :
    Local coefficient ks.length (((oriented Q d).take k).map ks.idxOf) := by
  let U:=prefixTree d Q k
  have ubst:U.IsBST:=(IsBST_iff_toKeyList_sorted _).mpr
    ((List.Pairwise.sublist (prefix_keys Q d k)) ((IsBST_iff_toKeyList_sorted Q).mp bst))
  have here:∀x∈U.toKeyList,x∈ks:=by
    intro x m;apply legal
    rw [←prefix_word];exact oriented_mem.mpr (mem_iff_mem_toKeyList.mpr m)
  let T:=U.map ks.idxOf
  let f:=rankDirections ks d
  have order:=Cut.map_bst_on U ks.idxOf ubst (fun x hx y hy xy=>index_strict ord (here x hx) (here y hy) xy)
  have ok:∀i∈T.toKeyList,i<ks.length:=by
    intro i im
    obtain ⟨v,vm,rfl⟩:=List.mem_map.mp ((Cut.map_keyList ..) ▸ im)
    exact List.idxOf_lt_length_of_mem (here _ vm)
  have w:oriented T f=((oriented Q d).take k).map ks.idxOf:=by
    rw [show T=U.map ks.idxOf from rfl,oriented_map U d f ks.idxOf (fun x hx=>rankDirections_at ks d (here _ hx))]
    simp only [U,prefix_word]
  rw [←w]
  refine ⟨fun j m=>ok j (mem_iff_mem_toKeyList.mp (oriented_mem.mp m)),?_⟩
  intro t xs dim old; rw [←dim]
  exact sparse_rank T f order t xs (by simpa [dim] using ok) old

theorem split_at_key (ks:List α) (ord:ks.Pairwise (·<·)) (v:α) :
    ∃L R:List α,ks=L++R ∧ (∀x∈L,x<v) ∧ ∀x∈R,v≤x := by
  induction ks with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x ks ih =>
    obtain ⟨before,rest⟩:=List.pairwise_cons.mp ord
    by_cases lt:x<v
    · obtain ⟨L,R,rfl,lo,hi⟩:=ih rest
      refine ⟨x::L,R,rfl,?_,hi⟩
      intro y m;rcases List.mem_cons.mp m with rfl|q
      · exact lt
      · exact lo y q
    · refine ⟨[],x::ks,rfl,by simp,?_⟩
      intro y m;rcases List.mem_cons.mp m with rfl|q
      · exact le_of_not_gt lt
      · exact (le_of_not_gt lt).trans (before _ q).le

theorem mapped_left (L R w:List α) (dom:∀x∈w,x∈L) :
    w.map (L++R).idxOf=w.map L.idxOf :=
  List.map_congr_left (fun x m=>List.idxOf_append_of_mem (dom x m))

theorem mapped_right (L R w:List α) (ord:(L++R).Pairwise (·<·)) (dom:∀x∈w,x∈R) :
    w.map (L++R).idxOf=shift L.length (w.map R.idxOf) := by
  simp only [shift,List.map_map]
  apply List.map_congr_left;intro x m
  have no:x∉L:=fun lm=>lt_irrefl x ((List.pairwise_append.mp ord).2.2 x lm x (dom _ m))
  exact List.idxOf_append_of_notMem no

end
end GreedyTraversal.MixedDFS
