import Splay.PassiveRounds
import Splay.RelaxedCohortTheft
import Splay.RelaxedExitOwner

/-! Two cuts from the same large sibling list require a genuine intervening
win by the lower member. A passive splice cannot supply this win. -/
namespace DequeSplay.Relaxed.Cohort
open Forest
variable {κ q : Nat}
noncomputable section
open Classical
namespace Follow
variable {H : Trace κ} {s : Nat} {seed : List Nat} (F : Follow H s seed)
theorem active_balance (width : H.PaidWidth q) {t} (valid : t<H.n) (start : s≤t) (active : Active H t (F.members t)) (pairs : H.pairs t≠[]) :
    2*(F.members (t+1)).length ≤ (F.members t).length+q+1 := by
  obtain ⟨pop,awake⟩:=active
  obtain ⟨pre,post,path⟩:=((F.next t start valid).of_active pop awake).1
  have st:=H.step t valid
  rw [pop] at st
  obtain ⟨K,m,shape,_,links,_⟩:=st.next_pop.2
  have ord:=H.ordered t valid.le
  have old:=(DequeSplay.Cohort.roots_sorted ord).imp Nat.ne_of_lt
  rw [path] at old
  have nodup:=(List.nodup_append.mp (List.nodup_append.mp old).1).2.1
  rw [shape] at ord path
  have defect := width t valid pairs
  rw [shape,links] at defect
  simp only [Forest.roots,List.length_cons,m.physical_rowsize] at defect
  obtain ⟨ys,L,R,_,_,balanced,erased⟩:=m.selected_window t K pre (F.members t) post ord path
  have shrink:=F.shrinks start (Nat.le_succ t) (by omega : t+1≤H.n)
  have sub : (F.members (t+1)).toFinset ⊆ ys.toFinset := by
    intro x hx
    have later:=List.mem_toFinset.mp hx
    apply List.mem_toFinset.mpr
    by_contra no
    rcases erased x (shrink.subset later) no with eq|⟨p,win⟩
    · have alive:=(F.placed (t+1) (by omega) (by omega)).alive later
      have notDead:=H.live_before_death (show t+1≤H.n by omega) alive
      omega
    · exact (F.resident start (Nat.le_succ t) (by omega) later t le_rfl (Nat.lt_succ_self _)).2 p
        (by simpa only [Trace.Capture,links] using win)
  have n : (F.members (t+1)).Nodup := nodup.sublist shrink
  have count := (Finset.card_le_card sub).trans (List.toFinset_card_le ys)
  rw [List.toFinset_card_of_nodup n] at count
  omega

end Follow
private theorem larger_inside_global {a : Forest} {x y : Nat} (g : a.Global x) (ord : a.Ordered)
    (xy : x < y) (live : y∈a.labels) : ∃X,a.Has x X ∧ y∈X.labels := by
  obtain ⟨pre,K,rfl⟩ := g
  have low := (List.pairwise_append.mp (show (pre.labels++(one x K).labels).Pairwise (·<·) by simpa [Ordered] using ord)).2.2
  simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons] at live
  refine ⟨K,by simp,?_⟩
  rcases live with m|eq|m
  · have bad := low y m x (by simp [one,labels]); omega
  · omega
  · exact m

theorem two_promotions_need_win {H : Trace κ} {s seed} (F : Follow H s seed) {i j y z : Nat}
    (start : s ≤ i) (order : i < j) (endT : j<H.n)
    (one : H.op i=.shift y) (two : H.op j=.shift z)
    (yi : y∈F.members i) (zj : z∈F.members j) :
    ∃u,i < u ∧ u < j ∧ Active H u (F.members u) ∧ H.pairs u≠[] := by
  classical
  apply Classical.byContradiction
  intro never
  have atI := F.next i start (by omega)
  have surviving := (F.shrinks (show s ≤ i+1 by omega) (show i+1 ≤ j by omega) (by omega)).subset zj
  have split := atI.shifted_member one yi
  have sorted := (F.placed i start (by omega)).sorted (H.ordered i (by omega))
  rw [split] at sorted
  have zy := (List.pairwise_append.mp sorted).2.2 z surviving y (by simp)
  have gy := (H.step i (by omega)).root_after (.inr (.inl one))
  have gz := (H.step j endT).root_after (.inr (.inl two))
  have validZi := (F.placed (i+1) (by omega) (by omega)).alive surviving
  obtain ⟨K,old⟩ := has_of_key validZi
  have outer : y∉K.labels := by
    intro m
    have not := root_not_below (H.ordered (i+1) (by omega)) old m
    obtain ⟨A,B,eq⟩ := gy
    exact not (by rw [eq]; simp [Forest.one,roots])
  have late := H.live_before_death (by omega : j+1≤H.n) (global_live gz)
  have yLive := H.survives_until (by omega : i+1 ≤ j+1) (by omega) (global_live gy) (by omega)
  obtain ⟨K',next,inside⟩ := larger_inside_global gz (H.ordered _ (by omega)) zy yLive
  have no : ∀t,i+1 ≤ t→t < j+1→∀w,¬H.Capture t z w := by
    intro u iu uj w capture
    have fired := (H.capture_installs (by omega) capture).1
    have neq : u≠j := by rintro rfl; rw [two] at fired; contradiction
    have held := (F.shrinks (show s ≤ u by omega) (show u ≤ j by omega) (by omega)).subset zj
    have root := ((H.capture_path capture).interior (H.ordered u (by omega))).1
    have pp : H.pairs u≠[] := fun neg=>by simpa [Trace.Capture,neg] using capture
    exact never ⟨u,by omega,by omega,⟨fired,z,held,root⟩,pp⟩
  obtain ⟨X,now,sub⟩ := no_gain_between (by omega : i+1 ≤ j+1) (by omega) late old no
  have same := has_unique (H.ordered _ (by omega)) now next
  exact outer (sub y (same ▸ inside))

theorem two_promotions_need_paid {H : Trace κ} {s seed} (F : Follow H s seed) (w : H.PaidWidth q)
    {i j y z : Nat} (start : s ≤ i) (order : i < j) (endT : j<H.n)
    (one : H.op i=.shift y) (two : H.op j=.shift z)
    (yi : y∈F.members i) (zj : z∈F.members j) (large : q+1<(F.members j).length) :
    ∃u,i < u ∧ u < j ∧ u∈F.paidDates := by
  obtain ⟨u,iu,uj,active,pp⟩:=two_promotions_need_win F start order endT one two yi zj
  have old:=(F.shrinks (show s ≤ u by omega) (show u ≤ j by omega) endT.le).length_le
  have post:=F.active_balance w (by omega) (by omega) active pp
  exact ⟨u,iu,uj,F.paid_mem.mpr ⟨F.mem_dates.mpr ⟨by omega,by omega,by omega,active,by omega⟩,pp⟩⟩

namespace Follow
theorem paid_theft_prefix_card {κ q : Nat} {H : Trace κ} {s seed} (F : Follow H s seed) (w : H.PaidWidth q)
    (horizon : Nat) (E : Finset Nat)
    (paid : ∀y∈E,∃t,s≤t ∧ t<horizon ∧ t<H.n ∧ y∈F.members t ∧ H.op t=.shift y) :
    E.card ≤ (F.paidDates.filter (·<horizon)).length+(q+3) := by
  classical
  let time (y : Nat) := if h:y∈E then Classical.choose (paid y h) else 0
  have ticket {y : Nat} (mem : y∈E) :
      s≤time y ∧ time y<horizon ∧ time y<H.n ∧ y∈F.members (time y) ∧ H.op (time y)=.shift y := by
    simpa [time,mem] using Classical.choose_spec (paid y mem)
  let B:=E.filter (fun y=>q+1<(F.members (time y)).length)
  let S:=E.filter (fun y=>(F.members (time y)).length≤q+1)
  let D:=(F.paidDates.filter (·<horizon)).toFinset
  let rank (y : Nat):=(D.filter (·<time y)).card
  have small : S.card≤q+1 := by
    rcases S.eq_empty_or_nonempty with empty|non
    · simp [empty]
    obtain ⟨y,ys,earliest⟩:=S.exists_min_image time non
    have old:=ticket (Finset.mem_filter.mp ys).1
    have bound: S ⊆ (F.members (time y)).toFinset := by
      intro z zs
      have now:=ticket (Finset.mem_filter.mp zs).1
      exact List.mem_toFinset.mpr ((F.shrinks old.1 (earliest _ zs) now.2.2.1.le).subset now.2.2.2.1)
    exact (Finset.card_le_card bound).trans ((List.toFinset_card_le _).trans (Finset.mem_filter.mp ys).2)
  have big : B.card≤D.card+1 := by
    apply (Finset.card_le_card_of_injOn (s:=B) (t:=Finset.range (D.card+1)) rank
      (fun y _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset ..)))) ?_).trans_eq (Finset.card_range _)
    intro x xm y ym same
    have tx:=ticket (Finset.mem_filter.mp xm).1
    have ty:=ticket (Finset.mem_filter.mp ym).1
    have sep {x y : Nat} (xm : x∈B) (ym : y∈B) (order : time x<time y) : rank x<rank y := by
      have tx:=ticket (Finset.mem_filter.mp xm).1
      have ty:=ticket (Finset.mem_filter.mp ym).1
      obtain ⟨u,lo,hi,dt⟩:=two_promotions_need_paid F w tx.1 order ty.2.2.1 tx.2.2.2.2 ty.2.2.2.2
        tx.2.2.2.1 ty.2.2.2.1 (Finset.mem_filter.mp ym).2
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset (by
        intro t m
        obtain ⟨td,tt⟩:=Finset.mem_filter.mp m
        exact Finset.mem_filter.mpr ⟨td,tt.trans order⟩)).mpr
      have ud : u∈D := by simp [D,dt,hi.trans ty.2.1]
      exact ⟨u,Finset.mem_filter.mpr ⟨ud,hi⟩,fun present=>by have := (Finset.mem_filter.mp present).2; omega⟩
    rcases lt_trichotomy (time x) (time y) with lt|eq|gt
    · exact (Nat.ne_of_lt (sep xm ym lt) same).elim
    · exact Op.shift.inj (tx.2.2.2.2.symm.trans (eq ▸ ty.2.2.2.2))
    · exact (Nat.ne_of_lt (sep ym xm gt) same.symm).elim
  have cover : E=B∪S := by
    ext y
    by_cases sz : q+1<(F.members (time y)).length
    · simp [B,S,sz]
    · simp [B,S,sz,Nat.le_of_not_gt sz]
  have total := Finset.card_union_le B S
  rw [←cover] at total
  have len : D.card≤(F.paidDates.filter (·<horizon)).length := List.toFinset_card_le _
  omega

end Follow
end
end DequeSplay.Relaxed.Cohort
