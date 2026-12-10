import Splay.BufferedVisibility

namespace DequeSplay.Relaxed.Trace
open Forest DequeMatrix DequeOscMatrix DequeHorizontal
variable {κ : Nat}

noncomputable def Buffered.visits {H : Trace κ} (a : H.Buffered) (J : TimeSlabs) : Finset Nat := by
  classical
  exact (Finset.range a.seen).filter (fun t => J.upper (J.index a.date) < t ∧ a.donor∈(H.atTime t).roots ∧ H.pairs t≠[])

structure Colored (H : Trace κ) (black : Nat→Prop) extends H.Buffered where
  keenness : toBuffered.Kept black

namespace Colored
variable {H : Trace κ} {black : Nat→Prop} {J : TimeSlabs} {K k : Nat}

noncomputable abbrev macroLag (a : H.Colored black) (J : TimeSlabs) := (a.toBuffered.visits J).card
theorem before (a : H.Colored black) : a.date<a.donor:=a.toBuffered.before
theorem target_after (a : H.Colored black) : a.donor<a.target:=a.toBuffered.afterDonor

theorem flank_le (a b : H.Colored black) (owners : a.donor<b.donor) (dates : a.date<b.date)
    (early : b.date<a.donor) : a.target≤b.target :=
  a.toBuffered.flank b.toBuffered a.keenness b.keenness owners dates early

theorem straddles (a b : H.Colored black) (owners : a.donor<b.donor) (dates : a.date<b.date)
    (cross : b.donor<a.target) : a.donor<b.seen :=
  a.toBuffered.straddles b.toBuffered a.keenness b.keenness owners dates cross

theorem same_date (a b : H.Colored black) (owners : a.donor=b.donor) (times : a.seen=b.seen) :
    a.date=b.date := by
  have cannot {a b : H.Colored black} (own : a.donor=b.donor) (eqt : a.seen=b.seen) :
      ¬a.target<b.target := by
    intro lt
    exact b.toBuffered.black_seal b.keenness (by omega) a.valid.le (own ▸ a.toBuffered.alive)
      (own ▸ a.target_after) lt a.keenness.2.1 a.toBuffered.roots.2
  have xa : a.target=b.target := le_antisymm (Nat.le_of_not_gt (cannot owners.symm times.symm))
    (Nat.le_of_not_gt (cannot owners times))
  exact H.tag_unique a.tag (by simpa only [times,xa] using b.tag)

theorem weak_flanking_activity {K : Nat} (x : H.Colored black) (a b : Fin (K+2)→H.Colored black)
    (lower : ∀i, (a i).target≤x.target) (upper : ∀i, x.target<(b i).target)
    (ranges : ∀i,(a i).date<(b i).date ∧ (b i).date<x.date)
    (apart : ∀i j, i<j → (b i).date<(a j).date)
    (old : ∀i,x.date<(a i).donor ∧ x.date<(b i).donor) : K<(H.farTimes x.target).length := by
  classical
  let pick (y : H.Colored black):H.Encounter:=Classical.choose y.toBuffered.physical_last
  have info (y : H.Colored black) : (pick y).target=y.target ∧ (pick y).date=y.date ∧ y.donor≤(pick y).donor :=
    Classical.choose_spec y.toBuffered.physical_last
  have result:=(pick x).weak_flanking_activity (fun i=>pick (a i)) (fun i=>pick (b i))
    (fun i=>by simpa only [(info _).1] using lower i) (fun i=>by simpa only [(info _).1] using upper i)
    (fun i=>by simpa only [(info _).2.1] using ranges i) (fun i j lt=>by simpa only [(info _).2.1] using apart i j lt)
    (fun i=>by rw [(info x).2.1]; exact ⟨(old i).1.trans_le (info _).2.2,(old i).2.trans_le (info _).2.2⟩)
  simpa only [(info x).1] using result

noncomputable def matrix (H : Trace κ) (black : Nat→Prop) (J : TimeSlabs) (k K : Nat) (R : Nat→Nat) : Matrix := by
  classical exact fun i j=>decide (∃a:H.Colored black,
    a.donor=R i ∧ J.index a.date=j ∧ a.macroLag J<k ∧ (H.farTimes a.target).length≤K)

theorem matrix_hit {R : Nat→Nat} {i j : Nat} : matrix H black J k K R i j=true ↔ ∃a:H.Colored black,
    a.donor=R i ∧ J.index a.date=j ∧ a.macroLag J<k ∧ (H.farTimes a.target).length≤K := by
  classical simp [matrix]

theorem across_bound (a : Nat→H.Colored black) (S : Finset Nat) (donor cut : Nat)
    (row : ∀i∈S,(a i).donor=donor) (column : ∀i∈S,J.index (a i).date=i)
    (old : ∀i∈S,J.upper i<cut) (late : ∀i∈S,cut<(a i).seen)
    (short : ∀i∈S,(a i).macroLag J<k) : S.card≤k := by
  classical
  by_cases non : S.Nonempty
  · obtain ⟨j,jm,last⟩:=S.exists_max_image (fun i=>(a i).seen) non
    have inj : Set.InjOn (fun i=>(a i).seen) (↑S) := by
      intro u um v vm eq
      have dates:=(a u).same_date (a v) ((row _ um).trans (row _ vm).symm) eq
      exact (column u um).symm.trans ((congrArg J.index dates).trans (column v vm))
    have charge : (S.erase j).card≤((a j).toBuffered.visits J).card := by
      apply Finset.card_le_card_of_injOn (fun i=>(a i).seen)
      · intro i im
        obtain ⟨ne,inside⟩:=Finset.mem_erase.mp im
        have earlier : (a i).seen<(a j).seen := lt_of_le_of_ne (last i inside)
          (fun eq=>ne (inj inside jm eq))
        change (a i).seen∈(Finset.range (a j).seen).filter _
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr earlier,by simpa only [column _ jm] using (old j jm).trans (late i inside),
          by simpa only [row j jm,←row i inside] using (a i).toBuffered.roots.1,(a i).paid⟩
      · intro u um v vm eq; exact inj (Finset.mem_of_mem_erase um) (Finset.mem_of_mem_erase vm) eq
    have total:=Finset.card_erase_add_one jm
    have less:=short j jm
    change ((a j).toBuffered.visits J).card<k at less
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]

theorem dead_of_columns {R : Nat→Nat} (x : H.Colored black)
    {laterRow guardDate : Nat} (after : x.donor<R laterRow) (early : guardDate<x.donor)
    (js : List Nat) (distinct : js.Nodup)
    (marks : ∀j∈js, J.index x.date<j ∧ j<J.index guardDate ∧ matrix H black J k K R laterRow j=true)
    (many : k<js.length) : x.target≤R laterRow := by
  classical
  apply Nat.le_of_not_gt; intro blocked
  let a : Nat→H.Colored black := fun j=>if h : j∈js then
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

theorem avoids {H : Trace κ} (black : Nat→Prop) (J : TimeSlabs) (k K : Nat) {r c : Nat} (R : Nat → Nat)
    (rows : ∀ a b, a < b → b < r → R a < R b) :
    AvoidMany (K+2) (k+1) (matrix H black J k K R) r c := by
  classical
  intro G js sorted inside
  apply Nat.lt_of_not_ge
  intro many
  let read := fun (h : Mark (matrix H black J k K R) r c) => Classical.choose (matrix_hit.mp h.hit)
  have info (h : Mark (matrix H black J k K R) r c) :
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

theorem rectangle (H : Trace κ) (black : Nat→Prop) (J : TimeSlabs) (k K : Nat) (r c : Nat) (R : Nat → Nat)
    (rows : ∀ a b, a < b → b < r → R a < R b) :
    mass (matrix H black J k K R) r c ≤ (k+1)*((5*chunkCoefficient)*((K+2)*max r c)+r) :=
  horizontal_rectangle (by omega) (by omega) (avoids black J k K R rows)

end Colored
end DequeSplay.Relaxed.Trace
