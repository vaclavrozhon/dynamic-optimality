import Geometry.TraversalTree
import Geometry.TraversalTrace

namespace DequeSplit.Tree

theorem preorder_mem {T : DequeSplit.Tree} {b k : Nat} :
    k∈T.preorder b ↔ b≤k ∧ k<b+T.size := by
  constructor
  · exact T.preorder_range b k
  · induction T generalizing b with
    | nil => simp [size,preorder]
    | node l s d r ih jh =>
      intro bounds
      simp only [size] at bounds
      simp only [preorder,List.mem_cons,List.mem_append]
      by_cases e : k=b+l.size
      · exact Or.inl e
      by_cases small : k<b+l.size
      · exact Or.inr (Or.inl (ih (by omega)))
      · exact Or.inr (Or.inr (jh (by omega)))

theorem preorder_nodup (T : DequeSplit.Tree) (b : Nat) : (T.preorder b).Nodup := by
  induction T generalizing b with
  | nil => simp [preorder]
  | node l s d r ih jh =>
    simp only [preorder,List.nodup_cons,List.mem_append,List.nodup_append]
    refine ⟨?_,ih _,jh _,?_⟩
    · rintro (hl|hr)
      · have := l.preorder_range _ _ hl; omega
      · have := r.preorder_range _ _ hr; omega
    · intro x hx y hy
      have := l.preorder_range _ _ hx; have := r.preorder_range _ _ hy; omega

end DequeSplit.Tree

namespace DequeTraversal.Trace
open DequeSplit
variable {n : Nat} (A : Trace n)

/-- A contiguous chronological segment with its absolute source ranks. -/
def Segment (t : Nat) (w : List Nat) : Prop := ∀i (h:i<w.length), A.src (t+i)=w[i]

theorem segment_head {t x w} (h : A.Segment t (x::w)) : A.src t=x := by
  have eq := h 0 (by simp)
  change A.src (t+0)=x at eq; simpa using eq

theorem segment_tail {t x w} (h : A.Segment t (x::w)) : A.Segment (t+1) w := by
  intro i hi
  have := h (i+1) (by simp; omega)
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this

theorem segment_left {t l r} (h : A.Segment t (l++r)) : A.Segment t l := by
  intro i hi
  exact (h i (by simp; omega)).trans (List.getElem_append_left hi)

theorem segment_right {t l r} (h : A.Segment t (l++r)) : A.Segment (t+l.length) r := by
  intro i hi
  have := h (l.length+i) (by simp; omega)
  simpa [List.getElem_append_right,Nat.add_assoc] using this

structure Component (t b k : Nat) : Prop where
  bounds : b+k≤n
  live : ∀x,b≤x→x<b+k→A.Live t x
  left : b=0 ∨ ¬A.Live t (b-1)
  right : ¬A.Live t (b+k)

theorem component_reach {t b k x y} (C : A.Component t b k)
    (xl:b≤x) (xr:x<b+k) :
    A.Reach t x y ↔ b≤y ∧ y<b+k := by
  constructor
  · intro h
    by_cases lo : y<b
    · obtain eq|dead := C.left
      · omega
      · exact False.elim (dead (h (b-1) (by omega) (by omega)))
    by_cases hi : b+k≤y
    · exact False.elim (C.right (h _ (by omega) (by omega)))
    · omega
  · intro ⟨yl,yr⟩ z zl zr; exact C.live _ (by omega) (by omega)

theorem after_left {t b l r} (C : A.Component t b (l+1+r)) (x : A.src t=b+l) :
    A.Component (t+1) b l := by
  refine ⟨by have := C.bounds; omega,?_,?_,?_⟩
  · intro k kl kr; exact A.live_succ (C.live _ kl (by omega)) (by omega)
  · rcases C.left with ze|dl
    · exact Or.inl ze
    · exact Or.inr fun h => dl (A.live_mono h (by omega))
  · exact fun h => h.2 t (by omega) x

theorem after_right {t b l r} (C : A.Component t b (l+1+r)) (x : A.src t=b+l) :
    A.Component (t+1) (b+l+1) r := by
  refine ⟨by have := C.bounds; omega,?_,Or.inr ?_,?_⟩
  · intro k kl kr; exact A.live_succ (C.live _ (by omega) (by omega)) (by omega)
  · intro h; exact h.2 t (by omega) (by omega)
  · intro h; exact C.right (by simpa [Nat.add_assoc] using A.live_mono h (show t≤t+1 by omega))

theorem component_skip {t u b k} (C : A.Component t b k) (tu:t≤u)
    (outside : ∀v,t≤v→v<u→A.src v<b) : A.Component u b k := by
  refine ⟨C.bounds,?_,?_,fun h => C.right (A.live_mono h tu)⟩
  · intro x xl xr
    have old := C.live _ xl xr
    refine ⟨old.1,fun v vu => ?_⟩
    by_cases early : v<t
    · exact old.2 _ early
    · have := outside v (by omega) vu; omega
  · rcases C.left with l|dl
    · exact Or.inl l
    · exact Or.inr fun h => dl (A.live_mono h tu)

theorem component_height_skip {t u b k} (C : A.Component t b k) (tu:t≤u)
    (outside : ∀v,t≤v→v<u→A.src v<b) {y} (yl:b≤y) :
    A.before u y=A.before t y := by
  apply A.unhit_constant tu
  intro v tv vu h; have lo := outside v tv vu
  rcases C.left with eq|dead
  · omega
  · exact dead (A.live_mono (A.hit_reach h (b-1) (by omega) (by omega)) tv)

def build (T : Tree) (C : Ceilings) (xs : List Int) (cold : ∀x∈xs,x≤0) : Trace T.size where
  src t := (T.preorder 0)[t]?.getD 0
  src_bound t ht := by
    have valid : t < (T.preorder 0).length := by simpa
    rw [List.getElem?_eq_getElem valid,Option.getD_some]
    have := T.preorder_range 0 _ (List.getElem_mem valid)
    omega
  src_inj t u ht hu h := by
    have h1 : t < (T.preorder 0).length := by simpa
    have h2 : u < (T.preorder 0).length := by simpa
    simp only [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2,Option.getD_some] at h
    exact (T.preorder_nodup 0).getElem_inj.mp h
  src_surj x hx := by
    have mem : x∈T.preorder 0 := Tree.preorder_mem.mpr (by omega)
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
    exact ⟨i,by simpa using hi,by simp [List.getElem?_eq_getElem hi,eq]⟩
  initial i := xs[i]?.getD 0
  initial_le i := by
    by_cases h : i<xs.length
    · simpa [List.getElem?_eq_getElem h] using cold _ (List.getElem_mem h)
    · simp [List.getElem?_eq_none (by omega : xs.length≤i)]
  leftCut t := C.left ((T.preorder 0)[t]?.getD 0)
  rightCut t := C.right ((T.preorder 0)[t]?.getD 0)

theorem build_segment (T : Tree) (C : Ceilings) (xs : List Int) (cold) :
    (build T C xs cold).Segment 0 (T.preorder 0) := by
  intro i hi; simp [build,List.getElem?_eq_getElem hi]

theorem start_component : A.Component 0 0 n := by
  refine ⟨by omega,fun x _ h => ⟨by omega,by intro v hv; omega⟩,Or.inl rfl,?_⟩
  intro h; have := h.1; omega

end DequeTraversal.Trace
