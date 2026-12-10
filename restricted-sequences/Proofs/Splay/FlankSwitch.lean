import Splay.CaptureCharge

/-! Increasing pairs of tag dates on opposite sides of a persistent target
force distinct true far operations. Endpoint admissions allow at most the
first interval to start before the target's birth. -/
namespace DequeSplay
open Forest

theorem Forest.Global.visible {s : Forest} {x} (h : s.Global x) : x∈s.roots := by
  obtain ⟨pre,C,rfl⟩ := h
  simp [one,roots]

namespace Step

theorem not_between_birth {t s op u a x b} (step : Step t s op u) (born : op.Born x)
    (small : a∈s.labels) (large : b∈s.labels) (ax : a<x) (xb : x<b) : False := by
  cases step with
  | push y _ _ lt =>
    have eq : y=x := by simpa [Op.Born] using born
    have := lt a small; omega
  | pushMax y _ _ lt =>
    have eq : y=x := by simpa [Op.Born] using born
    have := lt b large; omega
  | shift | pop => simp [Op.Born] at born

end Step
namespace Trace

noncomputable def farTimes (H : Trace) (x : Nat) : List Nat := by
  classical exact (List.range H.n).filter (fun t=>decide ((H.op t).Far x))

theorem mem_farTimes {H : Trace} {x t} : t∈H.farTimes x ↔ t<H.n ∧ (H.op t).Far x := by
  classical simp [farTimes]

theorem Receipt.global_on_date {H : Trace} (e : H.Receipt) :
    (H.atTime (e.date+1)).Global e.target :=
  (H.step e.date (by have := e.tagOnCapture.1; have := e.before; have := e.valid; omega)).root_after
    e.tagOnCapture.2.1

/-- Given K+2 ordered physical flanking date intervals, an upper bound K
on the target's whole-lifetime FAR count is impossible. -/
theorem flanking_activity {H : Trace} {K : Nat} (x : H.Receipt)
    (a b : Fin (K+2)→H.Receipt)
    (lower : ∀i, (a i).target<x.target) (upper : ∀i, x.target<(b i).target)
    (ranges : ∀i, (a i).date<(b i).date ∧ (b i).date<x.date)
    (apart : ∀i j, i<j → (b i).date<(a j).date)
    (old : ∀i, x.date<(a i).donor ∧ x.date<(b i).donor) :
    K<(H.farTimes x.target).length := by
  classical
  have valid : x.date<H.n := by have := x.before; have := x.valid; have := x.tagOnCapture.1; omega
  have xGlobal := x.global_on_date
  obtain ⟨u,early,birth⟩ := H.exists_birth (by omega : x.date+1≤H.n) (global_live xGlobal)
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
    exact (H.step u (by omega)).not_between_birth birth alg blg (lower i) (upper i)
  have force : ∀i : Fin (K+1), ∃t, (a i.succ).date<t ∧ t≤(b i.succ).date ∧ (H.op t).Far x.target := by
    intro i
    have bOld := bAfter i.castSucc
    have gap := apart i.castSucc i.succ (show i.val<i.val+1 from Nat.lt_succ_self _)
    have times := ranges i.succ
    have ok := old i.succ
    have aEnd := (a i.succ).target_after
    have xEnd := x.target_after
    have xCurrent := H.survives_until (by omega : u+1≤(a i.succ).date+1) (by omega)
      born.2.2 (by have := x.before; have := x.tagOnCapture.1; omega)
    obtain ⟨t,left,right,far⟩ := H.root_switch (by omega : (a i.succ).date+1≤(b i.succ).date+1)
      (by omega : (b i.succ).date+1≤x.date+1) (by omega) (by omega : x.date+1≤(a i.succ).target)
      (lower i.succ) (upper i.succ) (a i.succ).global_on_date xCurrent
      (b i.succ).global_on_date.visible xGlobal.visible
    exact ⟨t,by omega,by omega,far⟩
  let hit := fun i=>Classical.choose (force i)
  have bounds (i : Fin (K+1)) : (a i.succ).date<hit i ∧ hit i≤(b i.succ).date ∧ (H.op (hit i)).Far x.target :=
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

end Trace
end DequeSplay

