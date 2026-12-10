import Splay.ReceiptWeight

/-! Canonical chronological slabs cut at any chosen event dates. A slab
containing a marked promotion has a literal *last operation index*; a chosen
later donor is strictly beyond that last index. -/
namespace DequeSplay
namespace TimeSlabs

private def crossed (cuts : List Nat) (t : Nat) :=
  (cuts.filter (fun b=>decide (b≤t))).length

private theorem crossed_mono (cuts : List Nat) {s t : Nat} (le : s≤t) :
    crossed cuts s ≤ crossed cuts t := by
  induction cuts with
  | nil => simp [crossed]
  | cons x xs ih =>
    change ((x::xs).filter _).length ≤ ((x::xs).filter _).length
    change (xs.filter _).length ≤ (xs.filter _).length at ih
    by_cases a : x≤s <;> by_cases b : x≤t <;> simp_all <;> omega

private theorem crossed_strict (cuts : List Nat) {s d t : Nat} (cut : d∈cuts)
    (before : s<d) (after : d≤t) : crossed cuts s < crossed cuts t := by
  induction cuts with
  | nil => simp at cut
  | cons x xs ih =>
    change ((x::xs).filter _).length < ((x::xs).filter _).length
    rcases List.mem_cons.mp cut with h|m
    · subst x
      have base := crossed_mono xs (Nat.le_trans (Nat.le_of_lt before) after)
      unfold crossed at base
      simp [Nat.not_le_of_gt before,after]; omega
    · have next := ih m
      unfold crossed at next
      by_cases a : x≤s <;> by_cases b : x≤t <;> simp_all <;> omega

/-- After the trace horizon use singleton indices. This makes the upper
endpoint total on all naturals, even in the final cell of a finite history. -/
def cutIndex (cuts : List Nat) (n t : Nat) := crossed cuts t + (t-n)

theorem index_mono (cuts : List Nat) (n : Nat) {s t : Nat} (le : s≤t) :
    cutIndex cuts n s ≤ cutIndex cuts n t :=
  Nat.add_le_add (crossed_mono cuts le) (by omega)

theorem index_cut (cuts : List Nat) (n : Nat) {s d t : Nat}
    (cut : d∈cuts) (before : s<d) (after : d≤t) :
    cutIndex cuts n s < cutIndex cuts n t := by
  have a := crossed_strict cuts cut before after
  unfold cutIndex
  omega

private def bucket (cuts : List Nat) (n j : Nat) :=
  (List.range (n+j+1)).filter (fun t=>cutIndex cuts n t == j)

private theorem in_bucket (cuts : List Nat) (n t : Nat) : t∈bucket cuts n (cutIndex cuts n t) := by
  have le : t≤n+cutIndex cuts n t := by unfold cutIndex; omega
  simp [bucket]; omega

def cutUpper (cuts : List Nat) (n j : Nat) :=
  ((bucket cuts n j).max?).getD 0

theorem cut_upper_spec (cuts : List Nat) (n t : Nat) :
    t≤cutUpper cuts n (cutIndex cuts n t) ∧
      cutIndex cuts n (cutUpper cuts n (cutIndex cuts n t)) = cutIndex cuts n t := by
  let b := bucket cuts n (cutIndex cuts n t)
  have member : t∈b := in_bucket cuts n t
  have ne : b≠[] := by intro e; simp [e] at member
  have top := List.max_mem ne
  have ht := List.le_max_of_mem member
  have same : cutUpper cuts n (cutIndex cuts n t) = b.max ne := by
    change b.max?.getD 0=_
    rw [List.max?_eq_some_max ne]
    rfl
  rw [same]
  exact ⟨ht, by simpa using (List.mem_filter.mp top).2⟩

def ofCuts (cuts : List Nat) (n : Nat) : TimeSlabs where
  index := cutIndex cuts n
  upper := cutUpper cuts n
  contains t := (cut_upper_spec cuts n t).1
  separates := by
    intro a b ord
    apply Nat.le_of_not_gt; intro wrong
    have le := index_mono cuts n (Nat.le_of_lt wrong)
    rw [(cut_upper_spec cuts n a).2] at le
    omega

theorem within (cuts : List Nat) (n : Nat) {t : Nat} (valid : t≤n) :
    (ofCuts cuts n).index t ≤ cuts.length := by
  simpa [ofCuts,cutIndex,crossed,Nat.sub_eq_zero_of_le valid] using
    List.length_filter_le (fun d=>decide (d≤t)) cuts

theorem before_upper_cut (cuts : List Nat) (n : Nat) {a d : Nat} (member : d∈cuts) (early : a<d) :
    (ofCuts cuts n).upper ((ofCuts cuts n).index a) < d := by
  apply Nat.lt_of_not_ge
  intro wrong
  have strict := index_cut cuts n member early wrong
  change cutIndex cuts n a < cutIndex cuts n (cutUpper cuts n (cutIndex cuts n a)) at strict
  rw [(cut_upper_spec cuts n a).2] at strict
  omega

end TimeSlabs

namespace Trace.ReceiptRows
open DequeMatrix DequeHorizontal

private def rowAt (ds : List Nat) (i : Nat) := ds[i]?.getD 0

private theorem row_spec (ds : List Nat) (i : Nat) (hi : i<ds.length) :
    rowAt ds i=ds[i] := by simp [rowAt,List.getElem?_eq_getElem hi]

private theorem row_sum (ds : List Nat) (f : Nat→Nat) :
    sum ds.length (fun i=>f (rowAt ds i)) = (ds.map f).sum := by
  rw [←range_sum]
  have eq : (List.range ds.length).map (rowAt ds) = ds := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range]
      exact row_spec _ _ hj
  calc _ = (((List.range ds.length).map (rowAt ds)).map f).sum := by simp [List.map_map, Function.comp_def]
       _ = _ := by rw [eq]

theorem on_donors {H : Trace} {k K : Nat} (L : H.ReceiptRows k K)
    (ds : List Nat) (sort : ds.Pairwise (·<·)) (D : List Nat)
    (selected : ∀ d∈ds, ∀ e∈L.entries d, e.target∈D)
    (unique : ∀ d∈ds, ((L.entries d).map Receipt.target).Nodup) :
    (ds.map (fun d=>(L.entries d).length)).sum ≤
      (D.map (fun x=>(H.farTimes x).length)).sum +
      (k+1)*((k+1)*((5*chunkCoefficient)*((K+2)*(ds.length+1))+ds.length)) := by
  let J := TimeSlabs.ofCuts ds H.n
  let R := rowAt ds
  have withRow (i : Nat) (hi : i<ds.length) : R i ∈ ds := by
    simpa only [R,row_spec _ _ hi] using List.getElem_mem (l:=ds) hi
  have rows : ∀i j, i<j → j<ds.length → R i<R j := by
    intro i j lt hj
    have hi := Nat.lt_trans lt hj
    simpa only [R,row_spec ds i hi,row_spec ds j hj] using sort.rel_getElem_of_lt hi hj lt
  have cuts : CutsRows J R ds.length := by
    intro i hi a b early equal
    apply Nat.lt_of_not_ge; intro late
    have strict := TimeSlabs.index_cut ds H.n (withRow i hi) early late
    change J.index a < J.index b at strict
    omega
  have bounded : ∀i<ds.length, ∀e∈L.entries (R i), J.index e.date<ds.length+1 := by
    intro i _ e _
    have t := e.tagOnCapture.1
    have v := e.before
    have cap := e.valid
    exact Nat.lt_succ_of_le (TimeSlabs.within ds H.n (by omega))
  have cost := L.target_weight J R ds.length (ds.length+1) D
    (fun i h=>selected _ (withRow i h)) rows cuts bounded (fun i h=>unique _ (withRow i h))
  rw [Nat.max_eq_right (Nat.le_succ _)] at cost
  change sum ds.length (fun i=>(L.entries (rowAt ds i)).length)≤_ at cost
  rw [row_sum ds (fun d=>(L.entries d).length)] at cost
  exact cost

end Trace.ReceiptRows
end DequeSplay
