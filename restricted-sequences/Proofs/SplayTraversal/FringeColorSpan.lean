import SplayTraversal.FringeColorRow

/-! Restricting the initial credit to sampled real keys gives a tunable
single-span bound obtained directly from ordinary Splay. All dates below
are dates in the original history, including any prior outside queries. -/
namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath
open BinaryTree SplayTree SplayTraversal.Physical

theorem scaled_sum (f : Nat→Nat) (U C Z : Finset Nat) (sub : Z⊆U) (K : Nat) (pos : 0<K) :
    K*(∑c∈C,credit (fiber f c Z).card)≤U.card+C.card*(K*(1+Nat.clog 2 K)) := by
  have h:=Finset.sum_le_sum (s:=C) (fun c _=>scaled_credit K (fiber f c Z).card pos)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at h
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have total:=(sparse_fibers f C Z).trans (Finset.card_le_card sub)
  omega

theorem scaled_reserve {m lo hi : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (a : Fin (m+1))
    (f : Nat→Nat) (U : Finset Nat) (K : Nat) (pos : 0<K) :
    K*colorReserve f U T w a lo hi ≤ 4*U.card+4*K*(U.image f).card*(1+Nat.clog 2 K) := by
  have h0:=scaled_sum f U (U.image f) (supportSurface U T w a lo hi) (Finset.inter_subset_right) K pos
  have h1:=scaled_sum f U (U.image f) (supportBad U T w a lo hi) (Finset.inter_subset_right) K pos
  unfold colorReserve holding
  rw [Finset.sum_add_distrib]
  calc
    _ = 2*(K*(∑c∈U.image f,credit (fiber f c (supportSurface U T w a lo hi)).card))+
        2*(K*(∑c∈U.image f,credit (fiber f c (supportBad U T w a lo hi)).card)) := by ring
    _ ≤ 4*(U.card+(U.image f).card*(K*(1+Nat.clog 2 K))) := by omega
    _ = _ := by ring

/-- The native multi-label theorem, with an independently chosen footprint U.
Its startup involves only sampled keys and labels having a sample. -/
theorem color_span_local {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q) (av : Avoid231 w)
    (distinct : Function.Injective w) (bounds : lo≤hi) (a b : Fin (m+1)) (period : a ≤ b)
    (out : ∀i∈during a b,w i<lo ∨ hi<w i)
    (future : ∀i∈during a b,∀y∈rowHits T w i lo hi,∃d : Fin m,i < d ∧ w d=y)
    (f : Nat→Nat) (mono : Monotone f) (U : Finset Nat)
    (sample : ∀i∈during a b,∀y∈rowHits T w i lo hi,y∈U) (K : Nat) (kpos : 0<K) :
    K*(∑i∈during a b,(colors f (rowHits T w i lo hi)).card) ≤
      K*(15*(∑i∈during a b,positive T w i lo hi)+2*(∑i∈during a b,(receiptKeys T w i lo hi).card))+
      4*U.card+4*K*(U.image f).card*(1+Nat.clog 2 K) := by
  have start:=scaled_reserve (lo:=lo) (hi:=hi) T w a f U K kpos
  have raw:=time_telescope (fun i=>(colors f (rowHits T w i lo hi)).card)
    (fun i=>15*positive T w i lo hi+2*(receiptKeys T w i lo hi).card)
    (fun t=>colorReserve f U T w t lo hi) a b period
    (fun i mem=>by simpa only [Nat.add_assoc] using (color_row w bst has exhaustive av distinct bounds f mono U i (out i mem) (future i mem) (sample i mem)))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at raw
  have coarse : (∑i∈during a b,(colors f (rowHits T w i lo hi)).card)≤
      colorReserve f U T w a lo hi+(15*(∑i∈during a b,positive T w i lo hi)+2*(∑i∈during a b,(receiptKeys T w i lo hi).card)) := by omega
  have scaled:=Nat.mul_le_mul_left K coarse
  rw [Nat.mul_add] at scaled
  omega

theorem virgin_future {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (exhaustive : ∀q∈T,∃i,w i=q) (a b : Fin (m+1))
    (virgin : ∀i : Fin m,i.val < b.val → w i<lo ∨ hi<w i)
    (i : Fin m) (mem : i∈during a b) {y : Nat} (hit : y∈rowHits T w i lo hi) :
    ∃d : Fin m,i < d ∧ w d=y := by
  obtain ⟨seen,inr⟩:=List.mem_filter.mp hit
  have key:=mem_iff_mem_toKeyList.mp (visited_mem seen)
  rw [seq_keys] at key
  obtain ⟨d,eq⟩:=exhaustive y (mem_iff_mem_toKeyList.mpr key)
  refine ⟨d,?_,eq⟩
  by_contra no
  have dd:d.val ≤ i.val:=le_of_not_gt no
  have v:=virgin d (dd.trans_lt (during_mem.mp mem).2)
  simp only [inRange,decide_eq_true_eq] at inr
  omega

def footprint {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (a b : Fin (m+1)) (lo hi : Nat) :=
  (during a b).biUnion (fun i=>(rowHits T w i lo hi).toFinset)

theorem footprint_size {m lo hi : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (a b : Fin (m+1)) :
    (footprint T w a b lo hi).card≤∑i∈during a b,(rowHits T w i lo hi).length :=
  (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun _ _=>List.toFinset_card_le _))

/-- The physical single virgin interval theorem. Its size term is the genuine
volume V accumulated in the interval during the selected original span,
and its label count is the actual image of touched keys. -/
theorem color_span {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q) (av : Avoid231 w)
    (distinct : Function.Injective w) (bounds : lo≤hi) (a b : Fin (m+1)) (period : a ≤ b)
    (virgin : ∀i : Fin m,i.val < b.val → w i<lo ∨ hi<w i)
    (f : Nat→Nat) (mono : Monotone f) (K : Nat) (kpos : 0<K) :
    K*(∑i∈during a b,(colors f (rowHits T w i lo hi)).card) ≤
      K*(15*(∑i∈during a b,positive T w i lo hi)+2*(∑i∈during a b,(receiptKeys T w i lo hi).card))+
      4*(∑i∈during a b,(rowHits T w i lo hi).length)+
      4*K*((footprint T w a b lo hi).image f).card*(1+Nat.clog 2 K) := by
  let U:=footprint T w a b lo hi
  have cost:=color_span_local w bst has exhaustive av distinct bounds a b period
    (fun i mem=>virgin i (during_mem.mp mem).2)
    (fun i mem y hit=>virgin_future w exhaustive a b virgin i mem hit)
    f mono U (fun i mem y hit=>Finset.mem_biUnion.mpr ⟨i,mem,List.mem_toFinset.mpr hit⟩) K kpos
  have size:=footprint_size (lo:=lo) (hi:=hi) T w a b
  change U.card≤_ at size
  change _ ≤ _+_+4*K*(U.image f).card*(1+Nat.clog 2 K)
  omega

#print axioms color_span_local
#print axioms color_span
end SplayTraversal.Fringe
