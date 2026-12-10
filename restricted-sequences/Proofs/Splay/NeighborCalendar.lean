import Splay.FlankSwitch

/-! A later individual promotion of an already observed consecutive neighbor.
All fields of a mark name operations and literal root lists of the same trace. -/
namespace DequeSplay
open Forest
namespace Trace

/-- A consecutive observation seals the open interval through the smaller key's death. -/
theorem consecutive_seals (H : Trace) {v p x z t}
    (path : (H.atTime v).Consecutive p z) (vt : v≤t) (valid : t≤H.n)
    (early : t≤p) (px : p<x) (xz : x<z) : x∉(H.atTime t).roots := by
  obtain ⟨pr,zr,_,K,own,outside,interior⟩ := path.interior (H.ordered v (by omega))
  intro xr
  have old := H.between_cut vt valid early px xz (root_mem pr) (root_mem zr) (root_mem xr)
  have kept : (H.atTime v).Prefix p K := ⟨.nil,by simpa using own⟩
  have hidden := H.protected_until vt valid early (show p<z by omega) kept (root_mem zr) outside
  exact hidden.hidden (H.ordered t valid) (interior x old px xz) xr

theorem consecutive_successor_mono (H : Trace) {v t c z y}
    (old : (H.atTime v).Consecutive c z) (now : (H.atTime t).Consecutive c y)
    (vt : v≤t) (valid : t≤H.n) : z≤y := by
  obtain ⟨cr,yr,cy,_⟩ := now.interior (H.ordered t valid)
  have tc := H.live_before_death valid (root_mem cr)
  exact Nat.le_of_not_gt (fun small=>H.consecutive_seals old vt valid tc cy small yr)

structure NeighborMark (H : Trace) where
  donor : Nat
  target : Nat
  date : Nat
  seen : Nat
  seen_le : seen≤date
  valid : date<H.n
  live : date<donor
  path : (H.atTime seen).Consecutive donor target
  far : (H.op date).Far target

namespace NeighborMark
theorem target_after {H : Trace} (a : H.NeighborMark) : a.donor<a.target :=
  (a.path.interior (H.ordered _ (by have := a.seen_le; have := a.valid; omega))).2.2.1

theorem global_on_date {H : Trace} (a : H.NeighborMark) :
    (H.atTime (a.date+1)).Global a.target :=
  (H.step _ a.valid).root_after (.inr a.far)

/-- The earlier target is at most the later donor unless these are two
promotions of the same physical key. -/
theorem soft_increasing {H : Trace} (a b : H.NeighborMark)
    (rank : a.donor<b.donor) (dates : a.date<b.date) (overlap : b.date<a.donor) :
    a.target≤b.donor ∨ a.target=b.target := by
  have da := a.seen_le
  have db := b.seen_le
  have va := a.valid
  have vb := b.valid
  have bt := b.target_after
  by_cases late : a.target≤b.donor
  · exact .inl late
  · right
    rcases Nat.lt_trichotomy a.target b.target with small|same|big
    · rcases Nat.le_total a.seen b.seen with first|first
      · have br := (b.path.interior (H.ordered _ (by omega))).1
        exact (H.consecutive_seals a.path first (by omega) (by omega) rank (by omega) br).elim
      · have ar := (a.path.interior (H.ordered _ (by omega))).2.1
        exact (H.consecutive_seals b.path first (by omega) (by omega) (by omega) small ar).elim
    · exact same
    · exact (H.consecutive_seals a.path (by omega : a.seen≤b.date+1) (by omega) (by omega)
        (by omega) big b.global_on_date.visible).elim

/-- Repeated equal left flanks consume their own date; strictly smaller
flanks consume a forced three-key switch instead. In both cases the
charges lie in pairwise disjoint closed date intervals. -/
theorem weak_flanking_activity {H : Trace} {K : Nat} (x : H.NeighborMark)
    (a b : Fin (K+2)→H.NeighborMark)
    (lower : ∀i, (a i).target≤x.target) (upper : ∀i, x.target<(b i).target)
    (ranges : ∀i, (a i).date<(b i).date ∧ (b i).date<x.date)
    (apart : ∀i j, i<j → (b i).date<(a j).date)
    (old : ∀i, x.date<(a i).donor ∧ x.date<(b i).donor) :
    K<(H.farTimes x.target).length := by
  classical
  have valid := x.valid
  obtain ⟨u,early,birth⟩ := H.exists_birth (by omega : x.date+1≤H.n) (global_live x.global_on_date)
  have born := (H.step u (by omega)).born birth
  have bAfter : ∀i, u≤(b i).date := by
    intro i
    apply Nat.le_of_not_gt; intro bad
    have aTime := ranges i
    have ages := old i
    have aKey := (a i).target_after
    have bKey := (b i).target_after
    have alg := H.survives_until (by omega : (a i).date+1≤u) (by omega)
      (global_live (a i).global_on_date) (by omega)
    have blg := H.survives_until (by omega : (b i).date+1≤u) (by omega)
      (global_live (b i).global_on_date) (by omega)
    rcases Nat.lt_or_eq_of_le (lower i) with lt|eq
    · exact (H.step u (by omega)).not_between_birth birth alg blg lt (upper i)
    · rw [eq] at alg; exact born.2.1 alg
  have force : ∀i : Fin (K+1), ∃t, (a i.succ).date≤t ∧ t≤(b i.succ).date ∧ (H.op t).Far x.target := by
    intro i
    rcases Nat.lt_or_eq_of_le (lower i.succ) with lt|eq
    · have bOld := bAfter i.castSucc
      have gap := apart i.castSucc i.succ (show i.val<i.val+1 from Nat.lt_succ_self _)
      have times := ranges i.succ
      have ok := old i.succ
      have aEnd := (a i.succ).target_after
      have xEnd := x.target_after
      have xCurrent := H.survives_until (by omega : u+1≤(a i.succ).date+1) (by omega)
        born.2.2 (by have := x.live; omega)
      obtain ⟨t,left,right,far⟩ := H.root_switch (by omega : (a i.succ).date+1≤(b i.succ).date+1)
        (by omega : (b i.succ).date+1≤x.date+1) (by omega) (by omega : x.date+1≤(a i.succ).target)
        lt (upper i.succ) (a i.succ).global_on_date xCurrent
        (b i.succ).global_on_date.visible x.global_on_date.visible
      exact ⟨t,by omega,by omega,far⟩
    · exact ⟨_,Nat.le_refl _,Nat.le_of_lt (ranges i.succ).1,eq ▸ (a i.succ).far⟩
  let hit := fun i=>Classical.choose (force i)
  have bounds (i : Fin (K+1)) : (a i.succ).date≤hit i ∧ hit i≤(b i.succ).date ∧ (H.op (hit i)).Far x.target :=
    Classical.choose_spec (force i)
  have strictly {i j : Fin (K+1)} (lt : i<j) : hit i<hit j := by
    have h := apart i.succ j.succ (Fin.succ_lt_succ_iff.mpr lt)
    have := bounds i; have := bounds j; omega
  have distinct : (List.ofFn hit).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_ofFn]
    exact Nat.ne_of_lt (strictly (show (⟨i,by simpa using hi⟩ : Fin (K+1))<⟨j,by simpa using hj⟩ from lt))
  have subset : List.ofFn hit ⊆ H.farTimes x.target := by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    have h := bounds i; have := ranges i.succ
    exact mem_farTimes.mpr ⟨by omega,h.2.2⟩
  have count := distinct.length_le_of_subset subset
  rw [List.length_ofFn] at count
  omega

/-- Avoidance of the simultaneous five row-group oscillator on real dates.
The only target whose far budget is used is the central target. -/
theorem excludes_oscillator {H : Trace} {K : Nat}
    (guard x : H.NeighborMark) (a b : Fin (K+2)→H.NeighborMark)
    (m : Fin (K+1)→H.NeighborMark)
    (cap : (H.farTimes x.target).length≤K)
    (leftRows : ∀i, guard.donor<(a i).donor ∧ (a i).donor<x.donor)
    (middleRows : ∀j, x.donor<(m j).donor)
    (rightRows : ∀i j, (m j).donor<(b i).donor)
    (middleCols : ∀j, x.date<(m j).date ∧ (m j).date<guard.date)
    (middleOrder : ∀i j, i<j → (m i).date<(m j).date)
    (arms : ∀i, (a i).date<(b i).date ∧ (b i).date<x.date)
    (apart : ∀i j, i<j→(b i).date<(a j).date) : False := by
  classical
  have clock := guard.live
  have first := middleCols 0
  have left : ∀i, (a i).target≤x.target := by
    intro i
    have lr := leftRows i
    have ac := arms i
    rcases (a i).soft_increasing x lr.2 (by omega) (by omega) with low|same
    · exact Nat.le_trans low (Nat.le_of_lt x.target_after)
    · exact Nat.le_of_eq same
  have flanks : ∃j, x.target≤(m j).donor := by
    apply Classical.byContradiction
    intro none
    have names (j) : x.target=(m j).target := by
      have limits := middleCols j
      have guardBeforeX := Nat.lt_trans (leftRows 0).1 (leftRows 0).2
      exact (x.soft_increasing (m j) (middleRows j) limits.1 (by omega)).resolve_left
        (fun ok=>none ⟨j,ok⟩)
    let times := List.ofFn (fun j=>(m j).date)
    have uniq : times.Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ij
      simp only [times,List.getElem_ofFn]
      exact Nat.ne_of_lt (middleOrder _ _ (show (⟨i,by simpa [times] using hi⟩ : Fin (K+1))<
        ⟨j,by simpa [times] using hj⟩ from ij))
    have subset : times⊆H.farTimes x.target := by
      intro t mbr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mbr
      exact mem_farTimes.mpr ⟨(m j).valid,(names j) ▸ (m j).far⟩
    have count := uniq.length_le_of_subset subset
    simp [times] at count; omega
  obtain ⟨j,high⟩ := flanks
  have upper (i) : x.target<(b i).target := by
    have := rightRows i j; have := (b i).target_after; omega
  have old (i) : x.date<(a i).donor ∧ x.date<(b i).donor := by
    have := leftRows i; have := middleRows j; have := rightRows i j; omega
  exact Nat.not_lt_of_ge cap (x.weak_flanking_activity a b left upper arms apart old)

end NeighborMark
end Trace
end DequeSplay
