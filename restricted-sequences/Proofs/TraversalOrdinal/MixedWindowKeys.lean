import TraversalOrdinal.MixedWindowLocal
import Geometry.IntervalPhaseSegment

/-! Subtrees already passed when a window begins may no longer be in
the dictionary. Decompose the actual requested interval using only the
order of the retained physical keys. -/
namespace GreedyTraversal.MixedDFS
open BinaryTree SplayTree DequeSplit DequeSplit.Mixed DequeSplit.IntervalPhases DequePathSearch
noncomputable section
variable {α:Type} [LinearOrder α]

private theorem nodup_word (Q:BinaryTree α) (bst:Q.IsBST) (d:α→Bool) : (oriented Q d).Nodup := by
  induction Q with
  | nil => simp [oriented]
  | node x l r il ir =>
    have nl:=il (IsBST_left_of_IsBST bst)
    have nr:=ir (IsBST_right_of_IsBST bst)
    have lo:∀v∈oriented l d,v<x:=fun v m=>lt_of_IsBST_left _ _ _ bst (oriented_mem.mp m)
    have hi:∀v∈oriented r d,x<v:=fun v m=>gt_of_IsBST_right _ _ _ bst (oriented_mem.mp m)
    have dl:List.Disjoint (oriented l d) (oriented r d):=by
      intro v l r;exact (lo v l).asymm (hi v r)
    have lp:x∉oriented l d:=fun h=>lt_irrefl _ (lo _ h)
    have rp:x∉oriented r d:=fun h=>lt_irrefl _ (hi _ h)
    cases h:d x <;> simp [oriented,h,List.nodup_append,nl,nr,lp,rp]
    · rintro _ ha _ hb rfl; exact dl ha hb
    · rintro _ ha _ hb rfl; exact dl hb ha

/-- Every window has an expanding-hull phase decomposition relative to any
sorted physical dictionary containing the requested window alone. -/
theorem window_segment (Q:BinaryTree α) (bst:Q.IsBST) (d:α→Bool) (i k:Nat) (ks:List α)
    (ord:ks.Pairwise (·<·)) (legal:∀x∈((oriented Q d).drop i).take k,x∈ks) :
    Nonempty (Segment coefficient ks.length ((((oriented Q d).drop i).take k).map ks.idxOf)) := by
  induction Q generalizing i k ks with
  | nil => exact ⟨by simpa [oriented] using Segment.single (Local.silent coefficient ks.length)⟩
  | node x l r il ir =>
    cases i with
    | zero => exact ⟨Segment.single (prefix_local _ bst d k ks ord (by simpa using legal))⟩
    | succ j =>
      have bl:=IsBST_left_of_IsBST bst
      have br:=IsBST_right_of_IsBST bst
      cases hx:d x with
      | false =>
        simp only [oriented,hx,Bool.false_eq_true,ite_false,List.drop_succ_cons] at legal ⊢
        by_cases early:j≤(oriented l d).length
        · rw [List.drop_append_of_le_length early,List.take_append] at legal ⊢
          let A:=((oriented l d).drop j).take k
          let B:=(oriented r d).take (k-((oriented l d).drop j).length)
          obtain ⟨Lo,Hi,rfl,low,high⟩:=split_at_key ks ord x
          have adom:∀v∈A,v∈Lo:=by
            intro v h
            have h1:=List.mem_append.mp (legal v (List.mem_append_left B h))
            exact h1.elim id (fun e=>(False.elim (not_lt_of_ge (high _ e) (lt_of_IsBST_left _ _ _ bst (oriented_mem.mp (List.mem_of_mem_drop (List.mem_of_mem_take h)))))))
          have bdom:∀v∈B,v∈Hi:=by
            intro v h
            have h1:=List.mem_append.mp (legal v (List.mem_append_right A h))
            exact h1.elim (fun e=>(False.elim ((low _ e).asymm (gt_of_IsBST_right _ _ _ bst (oriented_mem.mp (List.mem_of_mem_take h)))))) id
          obtain ⟨job⟩:=il bl j k Lo (List.pairwise_append.mp ord).1 adom
          have last:=prefix_local r br d _ Hi (List.pairwise_append.mp ord).2.1 bdom
          change Nonempty (Segment coefficient (Lo++Hi).length ((A++B).map (Lo++Hi).idxOf))
          rw [List.length_append,List.map_append,mapped_left Lo Hi A adom,mapped_right Lo Hi B ord bdom]
          exact ⟨job.addRight last⟩
        · have exhausted:(oriented l d).drop j=[]:=List.drop_eq_nil_of_le (by omega)
          rw [List.drop_append,exhausted,List.nil_append] at legal ⊢
          exact ir br _ k ks ord legal
      | true =>
        simp only [oriented,hx,ite_true,List.drop_succ_cons] at legal ⊢
        by_cases early:j≤(oriented r d).length
        · rw [List.drop_append_of_le_length early,List.take_append] at legal ⊢
          let A:=((oriented r d).drop j).take k
          let B:=(oriented l d).take (k-((oriented r d).drop j).length)
          obtain ⟨Lo,Hi,rfl,low,high⟩:=split_at_key ks ord x
          have adom:∀v∈A,v∈Hi:=by
            intro v h
            have h1:=List.mem_append.mp (legal v (List.mem_append_left B h))
            exact h1.elim (fun e=>(False.elim ((low _ e).asymm (gt_of_IsBST_right _ _ _ bst (oriented_mem.mp (List.mem_of_mem_drop (List.mem_of_mem_take h))))))) id
          have bdom:∀v∈B,v∈Lo:=by
            intro v h
            have h1:=List.mem_append.mp (legal v (List.mem_append_right A h))
            exact h1.elim id (fun e=>(False.elim (not_lt_of_ge (high _ e) (lt_of_IsBST_left _ _ _ bst (oriented_mem.mp (List.mem_of_mem_take h))))))
          obtain ⟨job⟩:=ir br j k Hi (List.pairwise_append.mp ord).2.1 adom
          have last:=prefix_local l bl d _ Lo (List.pairwise_append.mp ord).1 bdom
          change Nonempty (Segment coefficient (Lo++Hi).length ((A++B).map (Lo++Hi).idxOf))
          rw [List.length_append,List.map_append,mapped_right Lo Hi A ord adom,mapped_left Lo Hi B bdom]
          exact ⟨job.addLeft last⟩
        · have exhausted:(oriented r d).drop j=[]:=List.drop_eq_nil_of_le (by omega)
          rw [List.drop_append,exhausted,List.nil_append] at legal ⊢
          exact il bl _ k ks ord legal

theorem window_keys (Q:BinaryTree α) (bst:Q.IsBST) (dir:α→Bool) (i k:Nat) (ks:List α)
    (sorted:ks.Pairwise (·<·)) (legal:∀x∈((oriented Q dir).drop i).take k,x∈ks)
    (t:Int) (xs:List Int) (dim:xs.length=ks.length) (old:Below t xs) :
    searchCost t xs ((((oriented Q dir).drop i).take k).map ks.idxOf) ≤ (coefficient+18)*ks.length := by
  let w:=((oriented Q dir).drop i).take k
  obtain ⟨seg⟩:=window_segment Q bst dir i k ks sorted legal
  let v:=w.map ks.idxOf
  have h:=seg.scalar v.length t xs dim old
  have nd:w.Nodup:=((List.take_sublist _ _).trans (List.drop_sublist _ _)).nodup (nodup_word Q bst dir)
  have wl:w.length≤ks.length:=nd.length_le_of_subset legal
  change searchCost t xs (v.take v.length) ≤ (coefficient+10)*ks.length+8*(v.take v.length).length at h
  simp only [List.take_length] at h
  have vl:v.length=w.length:=List.length_map ..
  change searchCost t xs v≤_
  have algebra:(coefficient+18)*ks.length=(coefficient+10)*ks.length+8*ks.length:=by ring
  omega

end
end GreedyTraversal.MixedDFS
#print axioms GreedyTraversal.MixedDFS.window_keys
