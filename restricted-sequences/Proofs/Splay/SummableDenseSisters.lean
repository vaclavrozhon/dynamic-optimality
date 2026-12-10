import Splay.SummableDenseWindow
import Splay.PassiveYoung
import Splay.RelaxedCohortObserve
import Splay.RelaxedCutWeight
/-! For fixed old donor p and next owner x, two distinct young transitions
use distinct genuine early pairing rows of the release at p. Moreover p
really captured x before both became members of that release. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open CohortBudget
open DequeSplay.Cohort (list_adj_parts)
noncomputable section
open Classical

def DenseYoung (H : Trace κ) (d k : Nat) (q : OwnerStep) : Prop :=
  ∃(v:q.old<H.n) (pop:H.op q.old=.pop q.old),
    ∃t∈(track H q.old v pop).firstDense d k,
      (q.next,q.target)∈((track H q.old v pop).activeRound t).ordinary

def denseYoungSteps (H : Trace κ) (d k : Nat) :=
  (steps H.ownerColumns).filter (fun q=>decide (DenseYoung H d k q))

private theorem young_mem {H : Trace κ} {w a : Nat} {q : OwnerStep} (m : q∈denseYoungSteps H w a) :
    DenseYoung H w a q := of_decide_eq_true (List.mem_filter.mp m).2

private theorem early_witness {H : Trace κ} {w a : Nat} {q : OwnerStep}
    (young : DenseYoung H w a q) {p x} (same : q.sister=(p,x))
    (valid : p<H.n) (pop : H.op p=.pop p) :
    ∃t∈(track H p valid pop).firstDense w a,∃e:H.Receipt,
      e.donor=x ∧ e.target=q.target ∧ e.acquire=t := by
  obtain ⟨qp,qx⟩:=Prod.mk.inj same
  subst p;subst x
  obtain ⟨v,y,t,time,hit⟩:=young
  exact ⟨t,time,((track H q.old v y).ordinary_mem.mp hit).2⟩

private theorem sister_raw {H : Trace κ} {w a : Nat} {q : OwnerStep} (young : DenseYoung H w a q) :
    q.sister∈H.rawPairs := by
  obtain ⟨v,y,t,time,hit⟩:=young
  let F:=track H q.old v y
  have mem : t∈F.dates := (F.paid_mem.mp (F.first_paid time)).1
  obtain ⟨valid,lower,_,_⟩:=F.mem_dates.mp mem
  obtain ⟨pre,post,split⟩:=list_adj_parts (F.ordinary_mem.mp hit).1
  have mm : q.next∈F.members t := by simp [split]
  obtain ⟨e,ep,en,_⟩:=F.resident_receipt (by omega) valid.le mm
  exact List.mem_flatMap.mpr ⟨e.acquire,List.mem_range.mpr (e.before.trans e.valid),
    by simpa only [Trace.Capture,OwnerStep.sister,ep,en] using e.pair⟩

theorem dense_young_sisters (H : Trace κ) (w a : Nat) :
    ((denseYoungSteps H w a).map OwnerStep.sister).Subperm ((List.replicate (a) H.rawPairs).flatten) := by
  classical
  apply List.subperm_iff_count.mpr
  rintro ⟨p,x⟩
  let L:=denseYoungSteps H w a
  let keep (q : OwnerStep):=q.sister==(p,x)
  let B:=L.filter keep
  have card : (L.map OwnerStep.sister).count (p,x)=B.toFinset.card := by
    have nd : B.Nodup:=((H.steps_nodup).filter _).filter _
    rw [List.toFinset_card_of_nodup nd]
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    rfl
  change (L.map OwnerStep.sister).count (p,x)≤_
  rw [card]
  by_cases no : B=[] 
  · simp [no]
  obtain ⟨q,qB⟩:=List.exists_mem_of_ne_nil B no
  have parts (z) (m : z∈B) : DenseYoung H w a z ∧ z.sister=(p,x) := by
    obtain ⟨inside,same⟩:=List.mem_filter.mp m
    exact ⟨young_mem inside,of_decide_eq_true (by simpa [keep] using same)⟩
  obtain ⟨qy,qs⟩:=parts q qB
  obtain ⟨qv,qp,_⟩:=qy
  have peq:= (Prod.mk.inj qs).1
  have valid : p<H.n := by simpa only [←peq] using qv
  have pop : H.op p=.pop p := by simpa only [←peq] using qp
  let D:=(track H p valid pop).firstDense w a
  have support (q : OwnerStep) (m : q∈B) :
      ∃t∈D,∃e:H.Receipt,e.donor=x ∧ e.target=q.target ∧ e.acquire=t :=
    early_witness (parts q m).1 (parts q m).2 valid pop
  let index (q : OwnerStep) := if m : q∈B then Classical.choose (support q m) else 0
  have dates (q) (m : q∈B) : index q∈D ∧ ∃e:H.Receipt,
      e.donor=x ∧ e.target=q.target ∧ e.acquire=index q := by
    simpa only [index,dite_eq_left m] using Classical.choose_spec (support q m)
  have cost:=Finset.card_le_card_of_injOn (s:=B.toFinset) (t:=D.toFinset) index
    (by intro q m;exact List.mem_toFinset.mpr (dates q (List.mem_toFinset.mp m)).1)
    (by
      intro u um w wm it
      have ua:=List.mem_toFinset.mp um
      have wa:=List.mem_toFinset.mp wm
      obtain ⟨e,ex,ez,et⟩:=(dates u ua).2
      obtain ⟨f,fx,fz,ft⟩:=(dates w wa).2
      have same:=e.equal_of_acquire f (ex.trans fx.symm) (et.trans (it.trans ft.symm))
      have target:=ez.symm.trans ((congrArg Trace.Receipt.target same).trans fz)
      obtain ⟨uo,uw⟩:=Prod.mk.inj ((parts u ua).2.trans (parts w wa).2.symm)
      cases u;cases w;simp_all)
  have limit : B.toFinset.card≤a := cost.trans ((List.toFinset_card_le D).trans (by simp [D,Follow.firstDense,List.length_take]))
  have actual : (p,x)∈H.rawPairs := qs ▸ sister_raw (parts q qB).1
  have pos:=List.count_pos_iff.mpr actual
  have big : a≤(a)*H.rawPairs.count (p,x) := by simpa using Nat.mul_le_mul_left (a) pos
  exact limit.trans (by simpa [List.count_flatten] using big)

end
end DequeSplay.Relaxed.Cohort
