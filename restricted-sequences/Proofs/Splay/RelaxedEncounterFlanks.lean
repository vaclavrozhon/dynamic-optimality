import Splay.RelaxedEncounterVisibility

/-! The physical root-switch applied to two flanks of a marked encounter.
An equal left-flank target supplies the FAR charge directly. -/
namespace DequeSplay.Relaxed.Trace.Encounter
open Forest
variable {κ : Nat}

theorem weak_flanking_activity {H : Trace κ} {K : Nat} (x : H.Encounter)
    (a b : Fin (K+2)→H.Encounter)
    (lower : ∀i, (a i).target≤x.target) (upper : ∀i, x.target<(b i).target)
    (ranges : ∀i, (a i).date<(b i).date ∧ (b i).date<x.date)
    (apart : ∀i j, i<j → (b i).date<(a j).date)
    (old : ∀i, x.date<(a i).donor ∧ x.date<(b i).donor) :
    K<(H.farTimes x.target).length := by
  classical
  have valid := x.tag.1.trans_le x.valid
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
      have gap := apart i.castSucc i.succ (show i.val < i.val + 1 from Nat.lt_succ_self _)
      have times := ranges i.succ
      have ok := old i.succ
      have aEnd := (a i.succ).target_after
      have xEnd := x.target_after
      have xCurrent := H.survives_until (by omega : u+1≤(a i.succ).date+1) (by omega)
        born.2.2 (by have := x.before; omega)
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

end DequeSplay.Relaxed.Trace.Encounter
