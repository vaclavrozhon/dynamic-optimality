import Splay.RelaxedEncounterFlanks
import Splay.ReceiptSlabs

/-! A single physical incidence matrix for a bounded set of center names
and consecutive date windows. Every entry is a still-tagged encounter
with small acquisition lag in its own center; cuts and durable links
are only consequences of the ordinary single-step rules. -/
namespace DequeSplay.Relaxed.Trace
variable {κ : Nat}
open DequeMatrix DequeOscMatrix DequeHorizontal

namespace Encounter
variable {H : Trace κ} {J : TimeSlabs} {K k : Nat}

noncomputable def matrix (H : Trace κ) (J : TimeSlabs) (k K : Nat) (R : Nat→Nat) : Matrix := by
  classical exact fun i j=>decide (∃a : H.Encounter,
    a.donor=R i ∧ J.index a.date=j ∧ a.macroLag J<k ∧ (H.farTimes a.target).length≤K)

theorem matrix_hit {R : Nat→Nat} {i j : Nat} :
    matrix H J k K R i j=true ↔ ∃a : H.Encounter,
    a.donor=R i ∧ J.index a.date=j ∧ a.macroLag J<k ∧ (H.farTimes a.target).length≤K := by
  classical simp [matrix]

/-- An arbitrary common donor, at an arbitrary earlier temporal cut.
If all listed targets still carry their distinct pre-cut tags at the
post-cut observations, all except the last are true earlier acquisitions
of the last encounter's donor. -/
theorem across_bound (a : Nat→H.Encounter) (S : Finset Nat) (donor cut : Nat)
    (row : ∀i∈S,(a i).donor=donor) (column : ∀i∈S,J.index (a i).date=i)
    (old : ∀i∈S,J.upper i<cut) (late : ∀i∈S,cut<(a i).seen)
    (short : ∀i∈S,(a i).macroLag J<k) : S.card≤k := by
  classical
  by_cases has : S.Nonempty
  · let j := S.max' has
    have last : j∈S := S.max'_mem _
    have order {i q : Nat} (im : i∈S) (qm : q∈S) (iq : i<q) :
        (a i).target<(a q).target ∧ (a i).seen<(a q).seen := by
      apply (a i).order_after (a q) ((row _ im).trans (row _ qm).symm)
      · exact J.time_lt (by simpa only [column _ im,column _ qm] using iq)
      · have boundDate := J.contains (a q).date
        rw [column _ qm] at boundDate
        exact boundDate.trans_lt ((old _ qm).trans (late _ im))
    let pool := (a j).macroPredecessors J
    have paid : (S.erase j).card ≤ (pool.image Receipt.target).card := by
      apply Finset.card_le_card_of_injOn (fun i=> (a i).target)
      · intro i hi
        obtain ⟨neq,mem⟩:=Finset.mem_erase.mp hi
        have ij : i<j := Nat.lt_of_le_of_ne (S.le_max' _ mem) neq
        obtain ⟨targets,times⟩:=order mem last ij
        have same := (row i mem).trans (row j last).symm
        obtain ⟨e,em,et,start,stop⟩:=H.neighbor_durable (a i).path
          (same ▸ (a j).path : (H.atTime (a j).seen).Consecutive (a i).donor (a j).target)
          times.le (a j).valid targets
        refine Finset.mem_image.mpr ⟨e,?_,et⟩
        change e∈(a j).macroPredecessors J
        simp only [macroPredecessors,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨em.trans same,by have := old j last; have := late i mem; rw [column j last]; omega,stop⟩
      · intro i hi q hq equal
        have im: i∈S := (Finset.mem_erase.mp hi).2
        have qm: q∈S := (Finset.mem_erase.mp hq).2
        rcases Nat.lt_trichotomy i q with lt|eq|gt
        · exact ((Nat.ne_of_lt (order im qm lt).1) equal).elim
        · exact eq
        · exact ((Nat.ne_of_lt (order qm im gt).1) equal.symm).elim
    have cost:=paid.trans Finset.card_image_le
    have total : (S.erase j).card + 1=S.card := Finset.card_erase_add_one last
    have lt : pool.card<k := short j last
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp has]

theorem dead_of_columns {R : Nat→Nat} (x : H.Encounter)
    {laterRow guardDate : Nat} (after : x.donor<R laterRow) (early : guardDate<x.donor)
    (js : List Nat) (distinct : js.Nodup)
    (marks : ∀j∈js, J.index x.date<j ∧ j<J.index guardDate ∧ matrix H J k K R laterRow j=true)
    (many : k<js.length) : x.target≤R laterRow := by
  classical
  apply Nat.le_of_not_gt; intro blocked
  let a : Nat→H.Encounter := fun j=>if h : j∈js then
    Classical.choose (matrix_hit.mp (marks j h).2.2) else x
  have info (j) (m : j∈js) :
      (a j).donor=R laterRow ∧ J.index (a j).date=j ∧ (a j).macroLag J<k := by
    have c := Classical.choose_spec (matrix_hit.mp (marks j m).2.2)
    simpa [a,m] using ⟨c.1,c.2.1,c.2.2.1⟩
  have bound : js.toFinset.card≤k :=
    across_bound a js.toFinset (R laterRow) x.donor
      (fun j m=>(info j (List.mem_toFinset.mp m)).1)
      (fun j m=>(info j (List.mem_toFinset.mp m)).2.1)
      (fun j m=>by
        have mj:=List.mem_toFinset.mp m
        have before:=J.separates (a:=(a j).date) (b:=guardDate)
          (by simpa only [(info j mj).2.1] using (marks j mj).2.1)
        rw [(info j mj).2.1] at before
        exact before.trans_lt early)
      (fun j m=>by
        have mj:=List.mem_toFinset.mp m
        have ii:=info j mj
        apply x.straddles (a j) (by omega) (J.time_lt (by simpa only [ii.2.1] using (marks j mj).1)) (by omega))
      (fun j m=>(info j (List.mem_toFinset.mp m)).2.2)
  rw [List.toFinset_card_of_nodup distinct] at bound
  omega

theorem avoids {H : Trace κ} (J : TimeSlabs) (k K : Nat) {r c : Nat} (R : Nat → Nat)
    (rows : ∀ a b, a < b → b < r → R a < R b) :
    AvoidMany (K+2) (k+1) (matrix H J k K R) r c := by
  classical
  intro G js sorted inside
  apply Nat.lt_of_not_ge
  intro many
  let read := fun (h : Mark (matrix H J k K R) r c) => Classical.choose (matrix_hit.mp h.hit)
  have info (h : Mark (matrix H J k K R) r c) :
      (read h).donor = R h.row ∧ J.index (read h).date = h.col ∧
      (read h).macroLag J<k ∧ (H.farTimes (read h).target).length≤K :=
    Classical.choose_spec (matrix_hit.mp h.hit)
  let guard := read G.guard
  let x := read G.center
  have guardTime := guard.before
  have gx := (info G.guard).1
  have xx := (info G.center).1
  have gFirst := rows _ _ G.early G.center.rowBound
  have mid := rows _ _ G.middle G.laterBound
  have early : guard.date < x.donor := by change (read G.guard).date < (read G.center).donor; dsimp [guard] at guardTime; omega
  have dead : x.target ≤ R G.later := dead_of_columns (J:=J) (k:=k) (K:=K) x (by dsimp [x]; omega) early
    js (sorted.imp Nat.ne_of_lt) (fun j mem => by
      obtain ⟨a,b,h⟩ := inside j mem
      simpa only [x, guard, (info G.center).2.1, (info G.guard).2.1] using And.intro a (And.intro b h))
    (by omega)
  let a := fun i => read (G.p i)
  let b := fun i => read (G.q i)
  have beforeGuard : x.date < guard.date := J.time_lt (by
    obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil (l:=js) (by rintro rfl; simp at many)
    obtain ⟨lo,hi,_⟩ := inside j m
    simpa only [x,guard,(info G.center).2.1,(info G.guard).2.1] using Nat.lt_trans lo hi)
  have old : ∀ i, x.date < (a i).donor ∧ x.date < (b i).donor := by
    intro i
    have ha := (info (G.p i)).1
    have hb := (info (G.q i)).1
    have left := rows _ _ (G.leftRows i).1 (G.p i).rowBound
    have right := rows _ _ (G.rightRows i) (G.q i).rowBound
    dsimp [a,b,guard] at *
    omega
  have intervals : ∀ i, (a i).date < (b i).date ∧ (b i).date < x.date := by
    intro i
    constructor
    · apply J.time_lt; simpa only [a,b,(info (G.p i)).2.1,(info (G.q i)).2.1] using (G.arms i).1
    · apply J.time_lt; simpa only [b,x,(info (G.q i)).2.1,(info G.center).2.1] using (G.arms i).2
  have lower : ∀ i, (a i).target ≤ x.target := by
    intro i
    have xa := old i
    have fs := intervals i
    have stop := x.target_after
    have upperRow := rows _ _ (G.leftRows i).2 G.center.rowBound
    have donor := (info (G.p i)).1
    exact (a i).flank_le x (by dsimp [a,x]; omega) (by omega) xa.1
  have upper : ∀ i, x.target < (b i).target := by
    intro i
    have beyond := rows _ _ (G.rightRows i) (G.q i).rowBound
    have last := (b i).target_after
    have eq := (info (G.q i)).1
    dsimp only [b] at *
    omega
  have apart : ∀ i j, i < j → (b i).date < (a j).date := by
    intro i j less
    apply J.time_lt
    simpa only [a,b,(info (G.q i)).2.1,(info (G.p j)).2.1] using G.order i j less
  have expensive := x.weak_flanking_activity a b lower upper intervals apart old
  have cap := (info G.center).2.2.2
  change (H.farTimes x.target).length≤K at cap
  omega

theorem rectangle (H : Trace κ) (J : TimeSlabs) (k K : Nat) (r c : Nat) (R : Nat → Nat)
    (rows : ∀ a b, a < b → b < r → R a < R b) :
    mass (matrix H J k K R) r c ≤ (k+1)*((5*chunkCoefficient)*((K+2)*max r c)+r) :=
  horizontal_rectangle (by omega) (by omega) (avoids J k K R rows)

end Encounter
end DequeSplay.Relaxed.Trace
