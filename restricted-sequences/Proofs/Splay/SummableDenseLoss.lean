import Splay.SummableDenseWindow

namespace DequeSplay.Relaxed.Trace.Summable
open Finset Forest CohortBudget
noncomputable section
open Classical
variable {κ : Nat} {H : Trace κ} {p : Nat}

theorem ordinary_lost {t x y : Nat} (F : Cohort.Follow H (p+1) (Cohort.names H p p))
    (paid : t∈F.paidDates) (ord : (x,y)∈(F.activeRound t).ordinary) :
    y∈F.members t ∧ y∉F.members (t+1) := by
  obtain ⟨when,_⟩:=F.paid_mem.mp paid
  obtain ⟨valid,start,_⟩:=F.mem_dates.mp when
  obtain ⟨adj,e,ex,ey,et⟩:=F.ordinary_mem.mp ord
  obtain ⟨a,b,split⟩:=DequeSplay.Cohort.list_adj_parts adj
  refine ⟨by simp [split],?_⟩
  intro after
  have no:=((F.next t start valid).kept_clean valid (F.placed t start valid.le) after).2 x
  exact no (by simpa only [ex,ey,et] using e.pair)

theorem remaining_names (F : Cohort.Follow H (p+1) (Cohort.names H p p))
    (d b : Nat) (hd : 0<d) (hb : 0<b) (E : Finset Nat)
    (use : ∀y∈E,∃t∈F.paidDates,t∉F.firstDense d (d*b) ∧ y∈F.members t ∧ y∉F.members (t+1)) :
    d*b*E.card≤b*residentVolume H p+d*(Cohort.names H p p).length := by
  let clock (y : Nat):= if m:y∈E then (use y m).choose else 0
  have info (y) (m : y∈E) : clock y∈F.paidDates ∧ clock y∉F.firstDense d (d*b) ∧
      y∈F.members (clock y) ∧ y∉F.members (clock y+1) := by
    simpa only [clock,dite_eq_left m] using (use y m).choose_spec
  let thin:=E.filter (fun y=>clock y∉F.denseDates d)
  let late:=E.filter (fun y=>¬clock y∉F.denseDates d)
  have low (t : Nat) (vt : t∈range H.n) : d*(thin.filter (fun y=>clock y=t)).card≤(liveResidents H p t).card := by
    let A:=thin.filter (fun y=>clock y=t)
    rcases A.eq_empty_or_nonempty with empty|⟨y,ym⟩
    · change d*A.card≤_; simp [empty]
    obtain ⟨inThin,eq⟩:=mem_filter.mp ym
    obtain ⟨inside,notDense⟩:=mem_filter.mp inThin
    have iy:=info y inside
    rw [eq] at iy notDense
    obtain ⟨when,np⟩:=F.paid_mem.mp iy.1
    obtain ⟨valid,start,_,act,_⟩:=F.mem_dates.mp when
    have strict : d*F.loss t<(F.members t).length := Nat.lt_of_not_ge (fun ge=>notDense (F.mem_dense.mpr ⟨iy.1,ge⟩))
    have sub : A⊆(F.members t).toFinset\(F.members (t+1)).toFinset := by
      intro z zm
      obtain ⟨zt,eqz⟩:=mem_filter.mp zm
      have iz:=info z (mem_filter.mp zt).1
      rw [eqz] at iz
      exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr iz.2.2.1,fun h=>iz.2.2.2 (List.mem_toFinset.mp h)⟩
    have sorted := ((F.placed t start valid.le).sorted (H.ordered t valid.le)).imp Nat.ne_of_lt
    have shrink := F.shrinks start (Nat.le_succ t) (show t+1≤H.n by omega)
    have incl : (F.members (t+1)).toFinset ⊆ (F.members t).toFinset :=
      fun z zmem=>List.mem_toFinset.mpr (shrink.subset (List.mem_toFinset.mp zmem))
    have cnt:=Finset.card_le_card sub
    rw [Finset.card_sdiff_of_subset incl,List.toFinset_card_of_nodup sorted,
      List.toFinset_card_of_nodup (sorted.sublist shrink)] at cnt
    exact (Nat.mul_le_mul_left d cnt).trans (strict.le.trans (visible_billed F start valid act np))
  have grouped:=Finset.card_eq_sum_card_fiberwise (s:=thin) (t:=range H.n) (f:=clock) (by
    intro y ym
    have paid:=(info y (mem_filter.mp ym).1).1
    exact mem_range.mpr (F.mem_dates.mp (F.paid_mem.mp paid).1).1)
  have small : d*thin.card≤residentVolume H p := by
    rw [grouped,Finset.mul_sum]
    exact Finset.sum_le_sum low
  have rest: late.card≤(Cohort.names H p p).length/b := by
    apply small_losses F _ late clock
    intro y ym
    obtain ⟨inside,dd⟩:=mem_filter.mp ym
    have h:=info y inside
    have when:=F.mem_dates.mp (F.paid_mem.mp h.1).1
    have cut:=F.late_size (d:=d) (k:=d*b) (t:=clock y) (by simpa using dd) h.2.1
    rw [Nat.mul_assoc] at cut
    have bound:=Nat.le_of_mul_le_mul_left cut hd
    exact ⟨when.2.1,when.1,h.2.2.1,(Nat.le_div_iff_mul_le hb).mpr (by simpa only [Nat.mul_comm b] using bound)⟩
  have whole : thin.card+late.card=E.card := Finset.card_filter_add_card_filter_not _
  have upper:=Nat.mul_le_mul_left b small
  have tail:=Nat.mul_le_mul_left d ((Nat.le_div_iff_mul_le hb).mp rest)
  rw [←whole,Nat.mul_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.add_le_add upper tail

end
end DequeSplay.Relaxed.Trace.Summable
