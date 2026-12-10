import Geometry.TraversalMirror

namespace DequeTraversal.Trace
variable {n : Nat} (A : Trace n)

def RightChild (v : Nat) : Prop := ∃k,A.src v<k ∧ A.Reach v (A.src v) k
def LeftChild (v : Nat) : Prop := ∃k,k<A.src v ∧ A.Reach v (A.src v) k

theorem sponsor_min {s u p y} (a : A.Adjacent s p y) (su : s<u)
    (unhit : ∀v,s<v→v<u→¬A.Hit v y) (hit : A.Hit u y)
    (right : A.src u<y) (minimum : A.MinRow u) :
    ∃v,v≤u ∧ A.src v=p ∧ A.RightChild v ∧ (A.src u=p ∨ A.src u=p+1) := by
  rcases A.return_min a su unhit hit right minimum with h|next
  · exact ⟨u,Nat.le_refl _,h.1,⟨y,right,A.hit_reach hit⟩,Or.inl h.1⟩
  · obtain ⟨v,sv,vu,eq,_⟩ := next.departed
    have tv := A.hit_time hit
    have g := A.corridor a sv (by omega) (fun w sw wv => unhit w sw (by omega))
    refine ⟨v,by omega,eq,⟨y,by have := a.ordered; omega,?_⟩,Or.inr next.neighbor⟩
    intro k kl kr
    by_cases e : k=p
    · rw [e,←eq]; exact A.source_live (by omega)
    · have := a.ordered; exact g.live k (by omega) (by omega)

theorem sponsor_max {s u y p} (a : A.Adjacent s y p) (su : s<u)
    (unhit : ∀v,s<v→v<u→¬A.Hit v y) (hit : A.Hit u y)
    (left : y<A.src u) (maximum : A.MaxRow u) :
    ∃v,v≤u ∧ A.src v=p ∧ A.LeftChild v ∧ (A.src u=p ∨ p=A.src u+1) := by
  have tv := A.hit_time hit
  have hy := (A.hit_live a.first).1
  have hp := (A.hit_live a.last).1
  have hx := A.src_bound u tv
  obtain ⟨v,vu,src,⟨k,lt,reach⟩,dist⟩ := A.mirror.sponsor_min (A.mirror_adjacent a) su
    (fun v sv vu h => unhit v sv vu ((A.mirror_hit (by omega) hy).mp h))
    ((A.mirror_hit tv hy).mpr hit) (by rw [mirror_src]; unfold revRank; omega) (A.mirror_min tv maximum)
  have hv := A.src_bound v (by omega)
  have hk := (reach k (Nat.min_le_right ..) (Nat.le_max_right ..)).1
  rw [mirror_src] at src lt dist reach
  refine ⟨v,vu,by unfold revRank at src; omega,⟨revRank n k,by unfold revRank at *; omega,?_⟩,?_⟩
  · apply (A.mirror_reach (by omega) hv (rev_lt hk)).mp; simpa [rev_rev hk] using reach
  · unfold revRank at dist; omega

theorem right_not_max {v} (h : A.RightChild v) : ¬A.MaxRow v := by
  obtain ⟨k,lt,reach⟩ := h; intro max; have := max k reach; omega

theorem left_not_min {v} (h : A.LeftChild v) : ¬A.MinRow v := by
  obtain ⟨k,lt,reach⟩ := h; intro min; have := min k reach; omega

end DequeTraversal.Trace
