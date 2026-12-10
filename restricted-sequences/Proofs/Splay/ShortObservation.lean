import Splay.BufferedVisibility
import Splay.RelaxedObservation
import Splay.PassiveAge

/-! Consecutive endpoints of internal matched pairs, and the clock which
also counts paid intervals on which the entire resident block was left alone. -/
namespace DequeSplay.Relaxed.Trace
open Forest Finset
variable {κ : Nat} {H : Trace κ}
noncomputable section
open Classical

def atEndpoint (H : Trace κ) (p t x : Nat) : Prop :=
  ∃ a b : H.Receipt, a.donor=p ∧ b.donor=p ∧ a.residentAt t ∧ b.residentAt t ∧
    H.Capture t a.target b.target ∧ (x=a.target ∨ x=b.target)

def allVisible (H : Trace κ) (p : Nat) : Finset Nat :=
  (Finset.range H.n).filter fun t=>H.pairs t≠[] ∧ ∃ a b : H.Receipt,
    a.donor=p ∧ b.donor=p ∧ a.residentAt t ∧ b.residentAt t ∧ a.target<b.target ∧
    a.target∈(H.atTime t).roots ∧ b.target∈(H.atTime t).roots

def betweenRoots (H : Trace κ) (t x y : Nat) :=
  (H.atTime t).roots.filter (fun z=>decide (x<z ∧ z<y))

structure ShortObservation (H : Trace κ) where
  left : H.Receipt
  right : H.Receipt
  sameDonor : left.donor=right.donor
  row : Nat
  leftLive : left.residentAt row
  rightLive : right.residentAt row
  valid : row<H.n
  paid : H.pairs row≠[]
  ordered : left.target<right.target
  leftEnd : H.atEndpoint left.donor row left.target
  rightEnd : H.atEndpoint left.donor row right.target
  nextEnd : ∀x,left.target<x → x<right.target → ¬H.atEndpoint left.donor row x
  position : ∃ pre post, (H.atTime row).roots=pre++left.target::(H.betweenRoots row left.target right.target++right.target::post)
  loss : (∃p,H.Capture row p left.target) ∨ (∃p,H.Capture row p right.target)
  unmatched : ∀z∈H.betweenRoots row left.target right.target, ∀a∈H.pairs row, a.1≠z ∧ a.2≠z

namespace ShortObservation
variable (o : H.ShortObservation)

def buffer := H.betweenRoots o.row o.left.target o.right.target

theorem roots : o.left.target∈(H.atTime o.row).roots ∧ o.right.target∈(H.atTime o.row).roots := by
  obtain ⟨pre,post,e⟩:=o.position
  rw [e]; simp

def buffered : H.Buffered where
  donor := o.left.target
  target := o.right.target
  date := o.right.date
  seen := o.row
  buffer := o.buffer
  position := o.position
  tag := o.right.resident_tag o.rightLive (root_mem o.roots.2)
  valid := o.valid
  paid := o.paid

def age := ((H.allVisible o.left.donor).filter (·<o.row)).card

theorem visible : o.row∈H.allVisible o.left.donor := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr o.valid,o.paid,
    o.left,o.right,rfl,o.sameDonor.symm,o.leftLive,o.rightLive,o.ordered,o.roots⟩

theorem age_row_unique (q : H.ShortObservation) (p : o.left.donor=q.left.donor)
    (same : o.age=q.age) : o.row=q.row := by
  have earlier (a b : H.ShortObservation) (eq : a.left.donor=b.left.donor) (lt : a.row<b.row) : a.age<b.age := by
    unfold age
    rw [←eq]
    exact DequeSplay.Cohort.earlier_round_rank_strict a.visible lt
  rcases Nat.lt_trichotomy o.row q.row with lt|eq|gt
  · have:=earlier o q p lt; omega
  · exact eq
  · have:=earlier q o p.symm gt; omega

theorem extent (q : H.ShortObservation) (l : o.left=q.left) (r : o.right=q.right)
    (t : o.row=q.row) : o=q := by cases o; cases q; simp_all

theorem left_row_unique (q : H.ShortObservation) (name : o.left.target=q.left.target)
    (eq : o.row=q.row) : o=q := by
  have d:=o.left.resident_donor_unique q.left name o.leftLive (eq ▸ q.leftLive)
  have ep : H.atEndpoint o.left.donor o.row q.right.target := by simpa only [d,eq] using q.rightEnd
  have ep' : H.atEndpoint q.left.donor q.row o.right.target := by simpa only [←d,←eq] using o.rightEnd
  have r : o.right.target=q.right.target := by
    rcases Nat.lt_trichotomy o.right.target q.right.target with lt|same|gt
    · exact (q.nextEnd _ (name ▸ o.ordered) lt ep').elim
    · exact same
    · exact (o.nextEnd _ (name ▸ q.ordered) gt ep).elim
  exact o.extent q (o.left.same_pair q.left d name)
    (o.right.same_pair q.right (o.sameDonor.symm.trans (d.trans q.sameDonor)) r) eq

theorem right_row_unique (q : H.ShortObservation) (name : o.right.target=q.right.target)
    (eq : o.row=q.row) : o=q := by
  have d:=o.right.resident_donor_unique q.right name o.rightLive (eq ▸ q.rightLive)
  have l:=o.sameDonor.trans (d.trans q.sameDonor.symm)
  have ep : H.atEndpoint o.left.donor o.row q.left.target := by simpa only [l,eq] using q.leftEnd
  have ep' : H.atEndpoint q.left.donor q.row o.left.target := by simpa only [←l,←eq] using o.leftEnd
  apply o.left_row_unique q _ eq
  rcases Nat.lt_trichotomy o.left.target q.left.target with lt|same|gt
  · exact (o.nextEnd _ lt (name ▸ q.ordered) ep).elim
  · exact same
  · exact (q.nextEnd _ gt (name ▸ o.ordered) ep').elim

end ShortObservation

instance shortFinite (H : Trace κ) : Fintype H.ShortObservation := by
  let code (o : H.ShortObservation) : H.Receipt×Fin H.n := ⟨o.right,⟨o.row,o.valid⟩⟩
  apply Fintype.ofInjective code
  intro a b eq
  obtain ⟨r,t⟩:=Prod.ext_iff.mp eq
  exact a.right_row_unique b (congrArg Receipt.target r) (congrArg Fin.val t)

abbrev shortPool (H : Trace κ) : Finset H.ShortObservation := Finset.univ

end
end DequeSplay.Relaxed.Trace
