import Splay.SummableSplitFees
import Splay.PassiveAllExits

/-! Every nonordinary exit belongs to a small surviving set, to one
of two boundary positions on a genuinely large visible row, or to a
shift separated from the next such shift by a large visible row. -/
namespace DequeSplay.Relaxed.Trace.Summable
open Finset Forest CohortBudget
open DequeSplay.Cohort (Least Greatest least_unique greatest_unique)
noncomputable section
open Classical
variable {κ : Nat} {H : Trace κ} {p : Nat}

theorem outside_fees (F : Cohort.Follow H (p+1) (Cohort.names H p p)) (L : Nat)
    (E : Finset Nat) (paid : ∀y∈E,∃t,t<y ∧ F.BadExit t y) :
    E.card≤L+1+3*(largeDates H p L).card := by
  let day (y : Nat) := if m:y∈E then (paid y m).choose else 0
  have info {y} (m : y∈E) : day y<y ∧ F.BadExit (day y) y := by
    simpa only [day,dite_eq_left m] using (paid y m).choose_spec
  let small := E.filter (fun y=>(F.members (day y)).length<L)
  let stolen := E.filter (fun y=>L≤(F.members (day y)).length ∧ H.op (day y)=.shift y)
  let rims := E.filter (fun y=>L≤(F.members (day y)).length ∧ H.op (day y)≠.shift y)
  have low : small.card≤L := by
    apply small_losses F L small day
    intro y ym
    obtain ⟨m,tiny⟩:=mem_filter.mp ym
    obtain ⟨_,st,valid,hit,_⟩:=info m
    exact ⟨st,valid,hit,tiny.le⟩
  have shifts : stolen.card≤(largeDates H p L).card+1 := by
    apply stolen_count F L stolen day
    intro y ym
    obtain ⟨m,large,op⟩:=mem_filter.mp ym
    obtain ⟨_,st,valid,hit,_⟩:=info m
    exact ⟨st,valid,hit,op,large⟩
  have endpoints (y : Nat) (mem : y∈rims) : day y∈largeDates H p L ∧
      (Least (F.members (day y)) y ∨ Greatest (F.members (day y)) y) := by
    obtain ⟨ey,large,op⟩:=mem_filter.mp mem
    obtain ⟨later,st,tH,ym,gone,external⟩:=info ey
    obtain ⟨act,side⟩:=(F.loss_cases st tH ym gone).resolve_left op
    have pp : H.pairs (day y)≠[] := by
      intro none
      apply gone
      apply (F.next (day y) st tH).kept_of_clean tH ym later
      · simp [act.1,Op.Far]
      · intro a cap
        simpa [Trace.Capture,none] using cap
    exact ⟨mem_filter.mpr ⟨mem_range.mpr tH,large.trans (visible_billed F st tH act pp)⟩,
      by rcases side with hd|tl|normal; exact .inl hd; exact .inr tl; exact (external normal).elim⟩
  let stamp (y : Nat) := (day y,decide (Least (F.members (day y)) y))
  have fee := Finset.card_le_card_of_injOn (s:=rims) (t:=largeDates H p L ×ˢ (Finset.univ : Finset Bool)) stamp
    (by intro y m; exact Finset.mem_product.mpr ⟨(endpoints y m).1,Finset.mem_univ _⟩) (by
      intro x mx y my eq
      have same : day x=day y := congrArg Prod.fst eq
      have dir : decide (Least (F.members (day x)) x) = decide (Least (F.members (day y)) y) := congrArg Prod.snd eq
      have a := (endpoints x mx).2
      have b := (endpoints y my).2
      rw [same] at a dir
      by_cases left : Least (F.members (day y)) x
      · have right : Least (F.members (day y)) y := by simpa [left] using dir
        exact least_unique left right
      · have right : ¬Least (F.members (day y)) y := by simpa [left] using dir
        exact greatest_unique (a.resolve_left left) (b.resolve_left right))
  have rimFee : rims.card≤2*(largeDates H p L).card := by simpa [Finset.card_product,Nat.mul_comm] using fee
  have cover : E⊆small∪stolen∪rims := by
    intro y m
    by_cases tiny : (F.members (day y)).length<L
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,tiny⟩))
    by_cases cut : H.op (day y)=.shift y
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨m,by omega,cut⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨m,by omega,cut⟩)
  have tally := (card_le_card cover).trans (card_union_le (small∪stolen) rims)
  have both := card_union_le small stolen
  omega

theorem date_fees (F : Cohort.Follow H (p+1) (Cohort.names H p p)) (L : Nat) :
    F.paidDates.length≤L+(largeDates H p L).card := by
  let ds:=F.paidDates.toFinset
  have exactSize : ds.card=F.paidDates.length := List.toFinset_card_of_nodup ((List.nodup_range.filter _).filter _)
  let small:=ds.filter (fun t=>(F.members t).length<L)
  let big:=ds.filter (fun t=>¬(F.members t).length<L)
  have high : big⊆largeDates H p L := by
    intro t tm
    obtain ⟨mem,large⟩:=mem_filter.mp tm
    obtain ⟨act,np⟩:=F.paid_mem.mp (List.mem_toFinset.mp mem)
    obtain ⟨valid,after,_,visible,_⟩:=F.mem_dates.mp act
    exact mem_filter.mpr ⟨mem_range.mpr valid,(le_of_not_gt large).trans (visible_billed F after valid visible np)⟩
  have low:=Finset.card_le_card_of_injOn (s:=small) (t:=range L) (fun t=>(F.members t).length)
    (fun _ tm=>mem_range.mpr (mem_filter.mp tm).2) (by
      have drop (t) (tm : t∈small) (u) (um : u∈small) (lt : t<u) : (F.members u).length<(F.members t).length := by
        obtain ⟨vt,atT,_,_,short⟩:=F.mem_dates.mp (F.paid_mem.mp (List.mem_toFinset.mp (mem_filter.mp tm).1)).1
        obtain ⟨vu,_,_⟩:=F.mem_dates.mp (F.paid_mem.mp (List.mem_toFinset.mp (mem_filter.mp um).1)).1
        exact ((F.shrinks (by omega : p+1≤t+1) lt vu.le).length_le).trans_lt short
      intro t tm u um eq
      rcases Nat.lt_trichotomy t u with left|same|right
      · exact ((drop t tm u um left).ne eq.symm).elim
      · exact same
      · exact ((drop u um t tm right).ne eq).elim)
  have cut : small.card+big.card=ds.card:=Finset.card_filter_add_card_filter_not _
  rw [card_range] at low
  have more:=card_le_card high
  omega

#print axioms outside_fees
#print axioms date_fees
end
end DequeSplay.Relaxed.Trace.Summable
