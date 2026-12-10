import Splay.RelaxedExitOwner
import Splay.PassiveTheft

/-! Counting the targets of genuine external exits for any chronological
prefix. In a multikey pop the two outer positions suffice, and once a
single resident remains there is only one possible remaining target. -/
namespace DequeSplay.Relaxed.Cohort.Follow
open Forest CohortBudget
open DequeSplay.Cohort (Least Greatest least_unique greatest_unique)
variable {κ : Nat} {H : Relaxed.Trace κ} {s : Nat} {seed : List Nat}

private theorem singleton_same {xs : List Nat} (len : xs.length<2) {x y : Nat}
    (a : x∈xs) (b : y∈xs) : x=y := by
  cases xs with
  | nil => simp at a
  | cons z zs =>
    have empty : zs.length=0 := by simpa using len
    have e:=List.length_eq_zero_iff.mp empty
    subst zs; simp at a b; exact a.trans b.symm

theorem paid_bad_prefix_card {q : Nat} (F : Follow H s seed) (w : H.PaidWidth q) (horizon : Nat) (E : Finset Nat)
    (paid : ∀y∈E,∃t,t<horizon ∧ t<y ∧ F.BadExit t y) :
    E.card ≤ (q+4)*(1+(F.paidDates.filter (·<horizon)).length) := by
  classical
  let day (y : Nat) := if m:y∈E then (paid y m).choose else 0
  have info {y} (m : y∈E) : day y<horizon ∧ day y<y ∧ F.BadExit (day y) y := by
    simpa only [day,dite_eq_left m] using (paid y m).choose_spec
  let ds := F.paidDates.filter (·<horizon)
  let D := ds.toFinset
  have size : D.card=ds.length := List.toFinset_card_of_nodup (((List.nodup_range.filter _).filter _).filter _)
  let small := E.filter (fun y=>(F.members (day y)).length<2)
  let stolen := E.filter (fun y=>H.op (day y)=.shift y)
  let rims := E.filter (fun y=>2≤(F.members (day y)).length ∧ H.op (day y)≠.shift y)
  have smallFee : small.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x mx y my
    obtain ⟨ex,sx⟩:=Finset.mem_filter.mp mx
    obtain ⟨ey,sy⟩:=Finset.mem_filter.mp my
    obtain ⟨_,_,ax,xH,xm,_⟩:=info ex
    obtain ⟨_,_,ay,yH,ym,_⟩:=info ey
    rcases le_total (day x) (day y) with xy|yx
    · exact singleton_same sx xm ((F.shrinks ax xy yH.le).subset ym)
    · exact singleton_same sy ((F.shrinks ay yx xH.le).subset xm) ym
  have theftFee : stolen.card≤ds.length+(q+3) := by
    apply F.paid_theft_prefix_card w horizon stolen
    intro y m
    obtain ⟨ey,op⟩:=Finset.mem_filter.mp m
    obtain ⟨inside,_,st,tH,ym,_⟩:=info ey
    exact ⟨_,st,inside,tH,ym,op⟩
  have endpoints (y : Nat) (mem : y∈rims) : day y∈D ∧
      (Least (F.members (day y)) y ∨ Greatest (F.members (day y)) y) := by
    obtain ⟨ey,many,op⟩:=Finset.mem_filter.mp mem
    obtain ⟨inside,later,st,tH,ym,gone,external⟩:=info ey
    obtain ⟨act,side⟩:=(F.loss_cases st tH ym gone).resolve_left op
    have pp : H.pairs (day y)≠[] := by
      intro none
      apply gone
      apply (F.next (day y) st tH).kept_of_clean tH ym later
      · simp [act.1,Op.Far]
      · intro p cap
        simpa [Trace.Capture,none] using cap
    have dur : day y∈F.paidDates := F.paid_mem.mpr ⟨F.mem_dates.mpr ⟨tH,st,many,act,F.shorter_of_loss st tH ym gone⟩,pp⟩
    exact ⟨by simp [D,ds,dur,inside],by rcases side with hd|tl|normal; exact .inl hd; exact .inr tl; exact (external normal).elim⟩
  let stamp (y : Nat) := (day y,decide (Least (F.members (day y)) y))
  have fee := Finset.card_le_card_of_injOn (s:=rims) (t:=D ×ˢ (Finset.univ : Finset Bool)) stamp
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
  have rimFee : rims.card≤2*ds.length := by
    simpa [Finset.card_product,size,Nat.mul_comm] using fee
  have cover : E⊆small∪stolen∪rims := by
    intro y m
    by_cases tiny : (F.members (day y)).length<2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,tiny⟩))
    by_cases cut : H.op (day y)=.shift y
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,cut⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,by omega,cut⟩)
  have tally := (Finset.card_le_card cover).trans (Finset.card_union_le (small∪stolen) rims)
  have both := Finset.card_union_le small stolen
  change E.card ≤ (q+4)*(1+ds.length)
  nlinarith only [tally,both,smallFee,rimFee,theftFee,Nat.zero_le (q*ds.length),Nat.zero_le ds.length]

end DequeSplay.Relaxed.Cohort.Follow

namespace DequeSplay.Relaxed.Cohort
open Forest CohortBudget
variable {κ : Nat} {H : Trace κ}

theorem owner_exit_lives {o : OwnerStep} (own : H.OwnerTransition o) {p : Nat}
    (F : Follow H (o.old+1) (names H o.old o.old)) (lo : o.old+1≤p) (valid : p<H.n)
    (present : o.target∈F.members p) : p<o.target := by
  obtain ⟨old,oo,ot⟩:=own.old
  obtain ⟨new,nn,nt⟩:=own.next
  have separation := old.next_acquisition new (ot.trans nt.symm) (by have:=own.increasing;omega)
  have before : p≤new.acquire := by
    by_contra! earlier
    have no := ((F.resident (u:=o.old+1) (v:=p) (by omega) lo valid.le present)
      new.acquire (by omega) earlier).2 new.donor
    exact no (by simpa only [←nt] using new.pair)
  have ord := H.ordered new.acquire (new.before.trans new.valid).le
  have h:=((H.capture_path new.pair).interior ord).2.2.1
  have e:=new.before
  omega

theorem ordinary_paid {F : Follow H p seed} {t x y : Nat} (d : t∈F.dates)
    (m : (x,y)∈(F.activeRound t).ordinary) : t∈F.paidDates := by
  obtain ⟨_,e,_,_,acq⟩:=F.ordinary_mem.mp m
  have cap:=e.pair
  rw [acq] at cap
  exact F.paid_mem.mpr ⟨d,fun none=>by simpa [Trace.Capture,none] using cap⟩

end DequeSplay.Relaxed.Cohort
