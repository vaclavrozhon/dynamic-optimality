import Splay.RelaxedCohortRelease
import Splay.CohortDefectAge
import Splay.RelaxedObservation
import Splay.CohortBudgetLedger

/-! Chronological lists of the genuine multiple-member pop rounds of a
released block. An internal pair is ordinary precisely when it is a true
persistent capture at that physical date. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open Forest
noncomputable section
open Classical

abbrev track (H : Trace κ) (p : Nat) (valid : p<H.n) (pop : H.op p=.pop p) :=
  follow H (p+1) (names H p p) (released valid pop)

theorem receipt_mem {H : Trace κ} (e : H.Receipt) :
    (e.acquire,e.target)∈acquisitions H e.donor e.donor :=
  (acquisition_mem H).mpr ⟨e.before,e.pair,fun u lo hi far =>
    e.tagOnRelease.2.2 u (Nat.lt_trans e.tagOnCapture.1 lo) (by omega) (.inr far)⟩

theorem of_mem_receipt {H : Trace κ} {p u y : Nat} (valid : p<H.n)
    (mem : (u,y)∈acquisitions H p p) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=y ∧ e.acquire=u := by
  obtain ⟨past,pair,hold⟩ := (acquisition_mem H).mp mem
  exact H.clean_receipt (by omega) pair hold

def Active (H : Trace κ) (t : Nat) (xs : List Nat) :=
  H.op t=.pop t ∧ ∃x∈xs,x∈(H.atTime t).roots

theorem Motion.of_active {t : Nat} {op : Op} {a b : Forest} {es xs ys}
    (m : Motion κ t op a b es xs ys) (pop : op=.pop t) (awake : ∃y∈xs,y∈a.roots) :
    (∃pre post,a.roots=pre++xs++post) ∧ 2*ys.length≤xs.length+κ+1 := by
  cases m with
  | quiet xs _ asleep =>
    obtain ⟨y,h,live⟩:=awake
    exact (asleep pop y h live).elim
  | steal ys y cut => rw [cut] at pop; contradiction
  | round pre xs post ys _ eq _ bal => exact ⟨⟨pre,post,eq⟩,bal⟩

theorem Follow.kept_of_clean {H : Trace κ} {s seed} (F : Follow H s seed) {u v z : Nat}
    (beginning : s≤u) (uv : u≤v) (endT : v≤H.n) (future : v≤z)
    (initial : z∈F.members u)
    (clean : ∀t,u≤t→t<v→¬(H.op t).Far z ∧ ∀p,¬H.Capture t p z) :
    z∈F.members v :=
  interval_induction (P:=fun t=>z∈F.members t) uv initial (by
    intro t ut tv held
    obtain ⟨nf,nc⟩ := clean t ut tv
    exact (F.next t (by omega) (by omega)).kept_of_clean (by omega) held (by omega) nf nc)

theorem receipt_donor_pop {H : Trace κ} (e : H.Receipt) : H.op e.donor=.pop e.donor := by
  have v:=lt_trans e.before e.valid
  have donor:=((H.capture_path e.pair).interior (H.ordered _ v.le)).1
  exact (H.exact_death v.le (root_mem donor)).2

namespace Follow
variable {H : Trace κ} {s : Nat} {seed : List Nat} (F : Follow H s seed)

def dates : List Nat := (List.range H.n).filter
  (fun t=>decide (s≤t ∧ 2≤(F.members t).length ∧ Active H t (F.members t) ∧
      (F.members (t+1)).length<(F.members t).length))

theorem mem_dates {t : Nat} : t∈F.dates ↔
    t<H.n ∧ s≤t ∧ 2≤(F.members t).length ∧ Active H t (F.members t) ∧
      (F.members (t+1)).length<(F.members t).length := by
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
    (∃pre post,(H.atTime t).roots=pre++F.members t++post) ∧
      2*(F.members (t+1)).length≤(F.members t).length+(κ+1) := by
  obtain ⟨valid,start,_,⟨pop,awake⟩,_⟩ := F.mem_dates.mp mem
  simpa [Nat.add_assoc] using (F.next t start valid).of_active pop awake

theorem size_between {u v : Nat} (one : u∈F.dates) (uv : u<v) (valid : v≤H.n) :
    (F.members v).length < (F.members u).length ∧
    2*(F.members v).length ≤ (F.members u).length+(κ+1) := by
  obtain ⟨_,lo,_,_,cut⟩:=F.mem_dates.mp one
  have now := (F.shrinks (show s≤u+1 by omega) (show u+1≤v by omega) valid).length_le
  have balanced := (F.date_path one).2
  omega

end Follow

def releaseOf (H : Trace κ) (p : Nat) (valid : p<H.n) (pop : H.op p=.pop p) : CohortBudget.Release :=
  let F := track H p valid pop
  ⟨p,names H p p,F.dates.map F.activeRound⟩

def release (H : Trace κ) (p : Nat) : CohortBudget.Release :=
  if h : p<H.n ∧ H.op p=.pop p then releaseOf H p h.1 h.2 else ⟨p,[],[]⟩

end
end DequeSplay.Relaxed.Cohort
