import Splay.CohortRelease
import Splay.CohortBudgetLedger

/-! Chronological lists of the genuine multiple-member pop rounds of a
released block. An internal pair is ordinary precisely when it is a true
persistent capture at that physical date. -/
namespace DequeSplay.Cohort
open Forest
noncomputable section
open Classical

abbrev track (H : Trace) (p : Nat) (valid : p<H.n) (pop : H.op p=.pop p) :=
  follow H (p+1) (names H p p) (released valid pop)

theorem receipt_mem {H : Trace} (e : H.Receipt) :
    (e.acquire,e.target)∈acquisitions H e.donor e.donor :=
  (acquisition_mem H).mpr ⟨e.before,e.pair,fun u lo hi far =>
    e.tagOnRelease.2.2 u (Nat.lt_trans e.tagOnCapture.1 lo) (by omega) (.inr far)⟩

theorem of_mem_receipt {H : Trace} {p u y : Nat} (valid : p<H.n)
    (mem : (u,y)∈acquisitions H p p) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=y ∧ e.acquire=u := by
  obtain ⟨past,pair,hold⟩ := (acquisition_mem H).mp mem
  exact H.clean_receipt (by omega) pair hold

theorem Motion.of_active {t : Nat} {op : Op} {a : Forest} {xs ys : List Nat}
    (m : Motion t op a xs ys) (pop : op=.pop t) (awake : ∃y∈xs,y∈a.roots) :
    ∃pre post,a.roots=pre++xs++post ∧ ys=keep (advance false pre) xs := by
  cases m with
  | quiet xs _ asleep =>
    obtain ⟨y,h,live⟩ := awake
    exact (asleep pop y h live).elim
  | steal ys y cut => rw [cut] at pop; contradiction
  | round pre xs post _ eq => exact ⟨pre,post,eq,rfl⟩

namespace Follow
variable {H : Trace} {s : Nat} {seed : List Nat} (F : Follow H s seed)

def dates : List Nat := (List.range H.n).filter
  (fun t=>decide (s≤t ∧ 2≤(F.members t).length ∧ Active H t (F.members t)))

theorem mem_dates {t : Nat} : t∈F.dates ↔
    t<H.n ∧ s≤t ∧ 2≤(F.members t).length ∧ Active H t (F.members t) := by
  simp [dates]

def activeRound (t : Nat) : CohortBudget.ActiveRound where
  members := F.members t
  ordinary := (CohortBudget.adj (F.members t)).filter (fun xy=>decide
    (∃e:H.Receipt,e.donor=xy.1 ∧ e.target=xy.2 ∧ e.acquire=t))
  ordered := List.filter_sublist ..

@[simp] theorem round_members (t : Nat) : (F.activeRound t).members = F.members t := rfl

theorem ordinary_mem {t x y : Nat} : (x,y)∈(F.activeRound t).ordinary ↔
    (x,y)∈CohortBudget.adj (F.members t) ∧ ∃e:H.Receipt,e.donor=x ∧ e.target=y ∧ e.acquire=t := by
  simp [activeRound]

theorem date_path {t} (mem : t∈F.dates) :
    ∃pre post,(H.atTime t).roots=pre++F.members t++post ∧
      F.members (t+1)=keep (advance false pre) (F.members t) := by
  obtain ⟨valid,start,_,pop,awake⟩ := F.mem_dates.mp mem
  exact (F.next t start valid).of_active pop awake

end Follow

def releaseOf (H : Trace) (p : Nat) (valid : p<H.n) (pop : H.op p=.pop p) : CohortBudget.Release :=
  let F := track H p valid pop
  ⟨p,names H p p,F.dates.map F.activeRound⟩

def release (H : Trace) (p : Nat) : CohortBudget.Release :=
  if h : p<H.n ∧ H.op p=.pop p then releaseOf H p h.1 h.2 else ⟨p,[],[]⟩

end
end DequeSplay.Cohort
