import SplaySplit.PerturbedNearCompiler

/-! Exact singleton classification on an interior-source interval row.
The only new exception is an actual extra-single key in that interval.
The remaining lower partners need only literal path adjacency; no
ordinary bottom-up parity is used in this classification. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayTraversal.Physical SplayTraversal.Fringe

namespace Packing

theorem tape_keys (p : Packing Nat) (lo hi : Nat) :
    (p.tape lo hi).map Prod.fst = (rayKeys p.frames).filter (inRange lo hi) := by
  induction p with
  | done => rfl
  | zig f p ih =>
    by_cases sel : lo ≤ f.key ∧ f.key ≤ hi <;>
      simp [tape,frames,rayKeys,select,sel,taggedPair,List.filter_append,inRange,ih]
  | double f g p ih =>
    by_cases a : lo ≤ f.key ∧ f.key ≤ hi <;> by_cases b : lo ≤ g.key ∧ g.key ≤ hi <;>
      simp [tape,frames,rayKeys,select,a,b,taggedPair,List.filter_append,inRange,ih,List.append_assoc]

theorem tape_seen (p : Packing Nat) {lo hi y : Nat} {role : Role}
    (hit : (y,role) ∈ p.tape lo hi) : y ∈ rayKeys p.frames ∧ lo ≤ y ∧ y ≤ hi := by
  have key : y ∈ (p.tape lo hi).map Prod.fst := List.mem_map.mpr ⟨(y,role),hit,rfl⟩
  rw [p.tape_keys] at key
  obtain ⟨seen,inside⟩ := List.mem_filter.mp key
  exact ⟨seen,by simpa [inRange] using inside⟩

/-- A retained upper-interval single is either an actual paid singleton,
an endpoint, or has a true adjacent lower frame. The latter is below the
old cutoff or belongs to the interval retiring at this source. -/
theorem own_single_partition {T : BinaryTree Nat} {x hi lo y : Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (single : (y,.single) ∈ p.tape (x+1) hi) :
    y ∈ hitsIn (x+1) hi T x ∧ (y ∈ p.extraKeys ∨ Extreme y (hitsIn (x+1) hi T x) ∨
      (∃ q, q < lo ∧ q < x ∧ Adjacent y q (visited T x)) ∨
      ∃ q, lo ≤ q ∧ q < x ∧ Adjacent y q (visited T x)) := by
  obtain ⟨on,xy,yh⟩ := p.tape_seen single
  have seen : y ∈ visited T x := by
    rw [visited_native bst has,←path]
    exact List.mem_append_left _ on
  refine ⟨List.mem_filter.mpr ⟨seen,by simp [inRange,xy,yh]⟩,?_⟩
  rcases p.singleton_reason single with paid | top | ⟨q,out,mat⟩
  · exact .inl paid
  · right; left
    apply top_extreme bst (.inl (Nat.lt_succ_self x)) ⟨xy,yh⟩
    rw [visited_native bst has,←path]
    exact top_append top _
  · have original : Adjacent y q (rayKeys (descend T x).2) := path ▸ mat
    have qne := frame_not_source bst (native_adj_hits original).2
    have actual : Adjacent y q (visited T x) := by
      rw [visited_native bst has]
      exact adjacent_append original _
    by_cases low : q ≤ x
    · have qx : q < x := lt_of_le_of_ne low qne
      by_cases below : q < lo
      · exact .inr (.inr (.inl ⟨q,below,qx,actual⟩))
      · exact .inr (.inr (.inr ⟨q,Nat.le_of_not_lt below,qx,actual⟩))
    · have beyond : hi < q := by omega
      right; left
      exact mixed_edge_extreme bst (.inl (Nat.lt_succ_self x)) ⟨xy,yh⟩ out
        (show ¬between y q x by unfold between; omega) qne actual

end Packing
end SplaySplit.Perturbed

#print axioms SplaySplit.Perturbed.Packing.tape_keys
#print axioms SplaySplit.Perturbed.Packing.tape_seen
#print axioms SplaySplit.Perturbed.Packing.own_single_partition
