import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-! Record batches of an arbitrary 312-avoiding permutation of the
physical consecutive key ranks. All indices are dates of the original word. -/
namespace SplayTraversal.Physical.Postorder
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} {w : Fin n  →  Nat}

def Avoid312 (w:Fin n → Nat) : Prop :=
  ∀i j k : Fin n,i < j → j < k → w j < w k → w k < w i → False

structure Schedule (w:Fin n → Nat) : Prop where
  bounded : ∀i,w i < n
  onto : ∀x < n,∃i,w i=x
  injective : Function.Injective w
  avoids : Avoid312 w

def Record (w:Fin n → Nat) (r:Fin n) : Prop := ∀i:Fin n,i < r → w i < w r
def prior (w:Fin n → Nat) (r:Fin n) : Finset Nat :=
  ((univ:Finset (Fin n)).filter (· < r)).image (fun i=>w i+1)
def low (w:Fin n → Nat) (r:Fin n) := (insert 0 (prior w r)).max' (by simp)
def records (w:Fin n → Nat) : Finset (Fin n) := univ.filter (Record w)

theorem earlier_low {d r:Fin n} (dr:d < r) : w d < low w r := by
  have m:w d+1 ∈ insert 0 (prior w r) :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,dr⟩))
  exact Finset.le_max' _ _ m

theorem low_zero {r:Fin n} (first:r.val=0) : low w r=0 := by
  have empty : prior w r=∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro z zm
    obtain ⟨i,im,_⟩:=mem_image.1 zm
    have h:= (mem_filter.1 im).2
    exact (Nat.not_lt_zero i.val) (first ▸ (show i.val < r.val from h))
  simp [low,empty]

theorem low_attained {r:Fin n} (later:0 < r.val) :
    ∃m:Fin n,m < r ∧ w m+1=low w r := by
  let d:Fin n:=⟨0,later.trans r.isLt⟩
  have pos : 0 < low w r := Nat.zero_lt_of_lt (earlier_low (w:=w) (d:=d) later)
  have mem : low w r ∈ insert 0 (prior w r) := max'_mem _ _
  obtain ⟨m,mm,eq⟩:=mem_image.1 ((mem_insert.1 mem).resolve_left pos.ne')
  exact ⟨m,(mem_filter.1 mm).2,eq⟩

theorem record_iff {r:Fin n} : Record w r ↔ low w r ≤ w r := by
  constructor
  · intro rec
    by_cases z:r.val=0
    · rw [low_zero z];omega
    · obtain ⟨m,mr,eq⟩:=low_attained (w:=w) (Nat.pos_of_ne_zero z)
      have:=rec m mr;omega
  · exact fun h i ir=>(earlier_low ir).trans_le h

namespace Schedule
variable (S:Schedule w)

def date (x:Nat) (h:x < n) : Fin n := (S.onto x h).choose

theorem value_date (x:Nat) (h:x < n) : w (S.date x h)=x := (S.onto x h).choose_spec

private def upperDates (i:Fin n) := (univ:Finset (Fin n)).filter (fun r=>w i ≤ w r)

private theorem own_upper (i:Fin n) : i ∈ upperDates (w:=w) i := mem_filter.mpr ⟨mem_univ _,le_rfl⟩

def batch (_S:Schedule w) (i:Fin n) : Fin n := (upperDates (w:=w) i).min' ⟨i,own_upper i⟩

theorem batch_le (i:Fin n) : S.batch i ≤ i := min'_le _ _ (own_upper i)

theorem batch_value (i:Fin n) : w i ≤ w (S.batch i) :=
  (mem_filter.1 (min'_mem _ _ : S.batch i ∈ upperDates i)).2

theorem before_batch {i j:Fin n} (early:j < S.batch i) : w j < w i := by
  apply lt_of_not_ge
  intro high
  exact early.not_ge (min'_le (upperDates (w:=w) i) j (mem_filter.mpr ⟨mem_univ _,high⟩) : S.batch i ≤ j)

theorem batch_record (i:Fin n) : Record w (S.batch i) :=
  fun _ h=>(S.before_batch h).trans_le (S.batch_value i)

theorem batch_bounds (i:Fin n) :
    low w (S.batch i) ≤ w i ∧ w i ≤ w (S.batch i) := by
  refine ⟨?_,S.batch_value i⟩
  by_cases z:(S.batch i).val=0
  · rw [low_zero z];omega
  obtain ⟨m,mr,eq⟩:=low_attained (w:=w) (Nat.pos_of_ne_zero z)
  have before:=S.before_batch mr
  omega

theorem batch_iff (i r:Fin n) (_rec:Record w r) :
    S.batch i=r ↔ low w r ≤ w i ∧ w i ≤ w r := by
  constructor
  · intro eq; rw [←eq]; exact S.batch_bounds _
  · rintro ⟨lo,hi⟩
    have le : S.batch i ≤ r := min'_le (upperDates (w:=w) i) r (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact le_antisymm le (le_of_not_gt (fun lt=>
      (earlier_low lt).not_ge (lo.trans (S.batch_value i))))

theorem batch_self (r:Fin n) : S.batch r=r ↔ Record w r := by
  constructor
  · intro eq;exact eq ▸ S.batch_record r
  · intro rec;exact (S.batch_iff r r rec).2 ⟨record_iff.1 rec,le_rfl⟩

theorem before_batch_source {i j:Fin n} (start:S.batch i ≤ j) (ji:j < i) : w i < w j := by
  rcases start.eq_or_lt with eq|lt
  · exact lt_of_le_of_ne (eq ▸ S.batch_value i) (fun same=>ji.ne (S.injective same).symm)
  by_contra! h
  have lower : w j < w i:= lt_of_le_of_ne h (S.injective.ne ji.ne)
  have top : w i < w (S.batch i) := lt_of_le_of_ne (S.batch_value i)
    (fun eq=>(lt.trans ji).ne (S.injective eq).symm)
  exact S.avoids _ _ _ lt ji lower top

include S in
theorem upper_exclusion {old i j:Fin n} (oi:old < i) (ij:i < j) (rise:w i < w j) :
    w old < w j :=
  lt_of_not_ge (fun le=>by
    rcases le.eq_or_lt with eq|lt
    · exact (oi.trans ij).ne (S.injective eq).symm
    · exact S.avoids old i j oi ij rise lt)

theorem batch_predecessor {i:Fin n} (notRecord:i ≠ S.batch i) :
    ∃p:Fin n,w p=w i+1 ∧ S.batch p=S.batch i ∧ p < i ∧
      ∀j:Fin n,p < j → j < i → w (S.batch i) < w j := by
  let r:=S.batch i
  have top : w i < w r:=lt_of_le_of_ne (S.batch_value _) (S.injective.ne notRecord)
  let p:=S.date (w i+1) (Nat.succ_le_of_lt top |>.trans_lt (S.bounded r))
  have wp:w p=w i+1:=S.value_date _ _
  have same:S.batch p=r:=(S.batch_iff p r (S.batch_record _)).2
    ⟨by have:low w r ≤ w i:=(S.batch_bounds i).1;omega,by omega⟩
  have rp:r ≤ p:=same ▸ S.batch_le p
  have pi:p < i:=by
    by_contra! ip
    rcases ip.eq_or_lt with eq|lt
    · have:=congrArg w eq;omega
    · have ri:r < i:=lt_of_le_of_ne (S.batch_le i) notRecord.symm
      have topP:w p < w r:=lt_of_le_of_ne (same ▸ S.batch_value p)
        (fun eq=>(ri.trans lt).ne (S.injective eq).symm)
      exact S.avoids r i p ri lt (by omega) topP
  refine ⟨p,wp,same,pi,?_⟩
  intro j pj ji
  have xj:=S.before_batch_source (i:=i) (rp.trans pj.le) ji
  have pjne:w p ≠ w j:=S.injective.ne pj.ne
  have pjv:w p < w j:=by omega
  by_contra! jr
  have jrn : j ≠ r:= (rp.trans_lt pj).ne.symm
  have below:w j < w r:=lt_of_le_of_ne jr (S.injective.ne jrn)
  rcases rp.eq_or_lt with eq|lt
  · exact (lt_irrefl (w r)) (((congrArg w eq).trans_lt pjv).trans below)
  · exact S.avoids r p j lt pj pjv below

theorem batch_guard {i:Fin n} (later:0 < (S.batch i).val) :
    ∃d m:Fin n,d.val+1=(S.batch i).val ∧ m < S.batch i ∧ w m+1=low w (S.batch i) ∧
      w d ≤ w m ∧ (∀t:Fin n,S.batch i ≤ t → t ≤ i → w d < w t) ∧
      (∀t:Fin n,S.batch i ≤ t → w t < w d ∨ w m < w t) := by
  let r:=S.batch i
  let d:Fin n:=⟨r.val-1,Nat.lt_of_le_of_lt (Nat.sub_le ..) r.isLt⟩
  have rd:d.val+1=r.val:=by change r.val-1+1=r.val;omega
  have dr:d < r:=show d.val < r.val by omega
  obtain ⟨m,mr,wm⟩:=low_attained (w:=w) (r:=r) later
  have dm:w d ≤ w m:=by have:=earlier_low (w:=w) dr;omega
  refine ⟨d,m,rd,mr,wm,dm,?_,?_⟩
  · intro t rt ti
    have dx:=S.before_batch (i:=i) dr
    rcases ti.eq_or_lt with eq|lt
    · subst t;exact dx
    · exact dx.trans (S.before_batch_source rt lt)
  · intro t rt
    by_cases below:w t < w d
    · exact .inl below
    right
    have dt:d < t:=dr.trans_le rt
    have low:w d < w t:=lt_of_le_of_ne (le_of_not_gt below) (S.injective.ne dt.ne)
    by_cases eq:m=d
    · exact eq ▸ low
    have md:m < d:=show m.val < d.val by
      have dif:m.val ≠ d.val:=fun z=>eq (Fin.ext z)
      have smaller:m.val < r.val:=mr
      omega
    exact S.upper_exclusion md dt low

end Schedule
end
end SplayTraversal.Physical.Postorder
