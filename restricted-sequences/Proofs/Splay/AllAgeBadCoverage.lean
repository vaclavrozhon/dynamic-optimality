import Splay.AllAgeDispatch
import Splay.AllAgeLag

/-! Assign all three actual rejected height-level incidences to entries of
the finite physical capture inventory. A different calendar is allowed at
each threshold and slack. No nonphysical holes are admitted to the columns. -/
namespace DequeSplay.Trace
open SplayAllAge
noncomputable section
open Classical

@[ext] structure DropSite (H : DequeSplay.Trace) where
  obs : H.ResidentObservation
  level : ℕ
  slack : ℕ

namespace DropSite
variable {H : DequeSplay.Trace}
abbrev Site := DropSite H

def top (s : Site (H:=H)) (h : ℕ→ℕ) := min (h s.obs.left.donor) (h s.obs.left.target)
def fits (s : Site (H:=H)) (h : ℕ→ℕ) := s.level ≤ s.top h ∧ s.slack=s.top h-s.level
def calendar (s : Site (H:=H)) (J : ℕ→ℕ→TimeSlabs) := J s.level s.slack

theorem eq_of_gap {s t : Site (H:=H)} {h} (sf : s.fits h) (tf : t.fits h)
    (same : s.obs=t.obs) (gap : s.slack=t.slack) : s=t := by
  have equal : s.top h=t.top h := by simp only [top,same]
  obtain ⟨sj,sg⟩ := sf
  obtain ⟨tj,tg⟩ := tf
  exact DropSite.ext same (by omega) gap

def Old (J : ℕ→ℕ→TimeSlabs) (s : Site (H:=H)) (e : H.Receipt) : Prop :=
  s.obs.right=e ∧ s.obs.slotEnd (s.calendar J)<s.obs.left.acquire

def Paired (s : Site (H:=H)) (e : H.Receipt) : Prop := s.obs.pairedReceipt e

def Final (J : ℕ→ℕ→TimeSlabs) (s : Site (H:=H)) (e : H.Receipt) : Prop :=
  ∃ w : H.NeighborTransfer, w.final=e ∧ s.obs.transfer w ∧
    s.obs.left.acquire ≤ s.obs.slotEnd (s.calendar J) ∧
    s.obs.slotEnd (s.calendar J)<w.first.seen

theorem same_old {s t : Site (H:=H)} {J e} (os : Old J s e) (ot : Old J t e)
    (c : s.obs.left.target=t.obs.left.target) : s.obs=t.obs := by
  have y := congrArg Receipt.target (os.1.trans ot.1.symm)
  have p := congrArg Receipt.donor (os.1.trans ot.1.symm)
  exact s.obs.keys_determine t.obs (s.obs.sameDonor.trans (p.trans t.obs.sameDonor.symm)) c y

theorem same_paired {s t : Site (H:=H)} {e} (os : Paired s e) (ot : Paired t e) : s.obs=t.obs :=
  s.obs.paired_recapture_unique t.obs e e os.1 os.2.1 os.2.2.1 ot.1 ot.2.1 ot.2.2.1
    (os.1.symm.trans ot.1) (os.2.1.symm.trans ot.2.1)

theorem same_final {s t : Site (H:=H)} {J e} (os : Final J s e) (ot : Final J t e) : s.obs=t.obs := by
  obtain ⟨w,ws,sw,hs,es⟩ := os
  obtain ⟨v,wt,st,ht,et⟩ := ot
  exact s.obs.transferred_bad_unique t.obs (s.calendar J) (t.calendar J) w v sw st hs ht es et
    (ws.trans wt.symm)

/-- All predecessor names that can charge this old receipt lie in
its one original unchanged lag subrun. Its active-round bound is the
only cohort-specific input to the counting step below. -/
def oldNames (Z : Finset (Site (H:=H))) (e : H.Receipt) : Finset ℕ :=
  (Z.filter (fun s=>s.obs.right=e ∧ e.date<s.obs.left.acquire)).image
    (fun s=>s.obs.left.target)

theorem mem_oldNames {Z : Finset (Site (H:=H))} {s e J}
    (sz : s∈Z) (old : Old J s e) : s.obs.left.target∈oldNames Z e := by
  apply Finset.mem_image_of_mem
  apply Finset.mem_filter.mpr
  have relation := (s.obs.late_center_in_lag _ old.2).1
  exact ⟨sz,old.1,old.1 ▸ relation⟩

/-- The true-lag assignment. The subrun premise states exactly how many
different old predecessor names could issue a bill; it is shared over all
levels and partitions. -/
theorem bad_mass (Z : Finset (Site (H:=H))) (J : ℕ→ℕ→TimeSlabs) (h : ℕ→ℕ)
    (edges : Finset H.Receipt) (lag : H.Receipt→ℕ) (b C : ℕ) (bp : 1≤b)
    (complete : ∀e:H.Receipt,e∈edges) (fit : ∀s∈Z,s.fits h)
    (bad : ∀s∈Z,s.obs.Bad (s.calendar J) (fun e=>lag e<lagCut b s.slack))
    (subrun : ∀ e∈edges,(oldNames Z e).card≤C*(1+Nat.log2 (1+lag e))) :
    b*Z.card ≤ (4*C+2)*(∑e∈edges,lag e) := by
  classical
  let fails (s : Site (H:=H)) (e : H.Receipt) := lagCut b s.slack ≤ lag e
  let A (e : H.Receipt) (c : ℕ) := Z.filter (fun s => s.obs.left.target=c ∧ Old J s e ∧ fails s e)
  let B (e : H.Receipt) := Z.filter (fun s=>Paired s e ∧ fails s e)
  let D (e : H.Receipt) := Z.filter (fun s=>Final J s e ∧ fails s e)
  let U (e : H.Receipt) := (oldNames Z e).biUnion (A e) ∪ B e ∪ D e
  have covered : Z⊆edges.biUnion U := by
    intro s sz
    cases bad s sz with
    | late after big =>
      have old : Old J s s.obs.right := ⟨rfl,after⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨s.obs.right,complete _,Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
      apply Finset.mem_biUnion.mpr
      exact ⟨_,mem_oldNames sz old,Finset.mem_filter.mpr ⟨sz,rfl,old,Nat.le_of_not_gt big⟩⟩
    | paired _ e real big =>
      exact Finset.mem_biUnion.mpr ⟨e,complete _,Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨sz,real,Nat.le_of_not_gt big⟩))⟩
    | transferred early _ w real atFirst big =>
      exact Finset.mem_biUnion.mpr ⟨w.final,complete _,Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨sz,⟨w,rfl,real,early,atFirst⟩,Nat.le_of_not_gt big⟩)⟩
  have localFee (e : H.Receipt) (ee : e∈edges) : b*(U e).card ≤ (4*C+2)*lag e := by
    have old := old_lag_bundle (oldNames Z e) (A e) (fun _ s=>s.slack) b (lag e) C bp (subrun e ee)
      (by
        intro c _ s hs t ht gap
        obtain ⟨sz,sc,so,_⟩ := Finset.mem_filter.mp hs
        obtain ⟨tz,tc,to',_⟩ := Finset.mem_filter.mp ht
        exact eq_of_gap (fit s sz) (fit t tz) (same_old so to' (sc.trans tc.symm)) gap)
      (by intro c _ s hs; exact (Finset.mem_filter.mp hs).2.2.2)
    have paired := single_lag_bundle (B e) (fun s=>s.slack) b (lag e) bp
      (by
        intro s hs t ht gap
        obtain ⟨sz,sp,_⟩ := Finset.mem_filter.mp hs
        obtain ⟨tz,tp,_⟩ := Finset.mem_filter.mp ht
        exact eq_of_gap (fit s sz) (fit t tz) (same_paired sp tp) gap)
      (by intro s hs;exact (Finset.mem_filter.mp hs).2.2)
    have fin := single_lag_bundle (D e) (fun s=>s.slack) b (lag e) bp
      (by
        intro s hs t ht gap
        obtain ⟨sz,sf,_⟩ := Finset.mem_filter.mp hs
        obtain ⟨tz,tf,_⟩ := Finset.mem_filter.mp ht
        exact eq_of_gap (fit s sz) (fit t tz) (same_final sf tf) gap)
      (by intro s hs;exact (Finset.mem_filter.mp hs).2.2)
    have counts : (U e).card≤(∑c∈oldNames Z e,(A e c).card)+(B e).card+(D e).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_biUnion_le ..) _)) _)
    have mult := Nat.mul_le_mul_left b counts
    simp only [Nat.mul_add] at mult
    nlinarith only [mult,old,paired,fin]
  have before := (Finset.card_le_card covered).trans (Finset.card_biUnion_le ..)
  have sum := Finset.sum_le_sum (s:=edges) localFee
  rw [←Finset.mul_sum,←Finset.mul_sum] at sum
  exact (Nat.mul_le_mul_left b before).trans sum

end DropSite
end
end DequeSplay.Trace
