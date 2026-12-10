import Geometry.ShoreWords
import Geometry.NormalizedLinear

/-! The two physical arm bounds give an unconditional bound on the normalized
clocked deque. The lifetimes, FAR thresholds and both arm histories are
constructed from the input; no scan, graph or matrix certificates are needed. -/
namespace DequeTwoShore
open DequeArm DequeHeights

private theorem quiet_hits (A : Arm) (t : Nat)
    (quiet : (A.op t=.idle) ∨ ∃z,A.op t=.push z) : A.hits t=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  rcases A.mem_hits.mp hx with near | ⟨b,far,_⟩
  · have c := near.1
    rcases quiet with idle | ⟨z,push⟩ <;> simp_all
  · rcases quiet with idle | ⟨z,push⟩ <;> simp_all

private theorem paid_step (A : Arm) (t : Nat) :
    (A.op t).command.cost t (A.profile t) =
      (A.hits t).length + Command.admission (A.op t).command := by
  rw [A.cost_step]
  cases op : A.op t with
  | idle => simp [quiet_hits A t (.inl op),Op.command,Command.admission]
  | push z => simp [quiet_hits A t (.inr ⟨_,op⟩),Op.command,Command.admission]
  | near | far _ => simp [Op.command,Command.admission]

/-- Every command pays its actual contacts and its admission, on the same
chronological axis as the physical array. -/
private theorem word_receipt (A : Arm) (t : Nat) (w : List Command)
    (code : ∀i (hi : i<w.length), (A.op (t+i)).command=w[i]) :
    wordCost t (A.profile t) w =
    ((List.range w.length).map (fun i=>(A.hits (t+i)).length)).sum+admissions w := by
  induction w generalizing t with
  | nil => simp [wordCost,admissions]
  | cons c w ih =>
    have head : (A.op t).command=c := code 0 (by simp)
    have rest := ih (t+1) (by
      intro i hi
      have eq := code (i+1) (by simp; omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using eq)
    simp only [wordCost,←head,Arm.profile_step,rest,paid_step,List.length_cons,
      List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,Nat.add_zero,
      admissions,Function.comp_def]
    simp only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1]
    omega

/-- A single labeled run meeting the empty-end convention is complete, including
labels whose dates lie outside its horizon by default in the infinite arm model. -/
private theorem completed (A : Arm) (n : Nat) (ended : ∀t,n≤t → A.keys t=[]) :
    ∀x,A.birth x<x → x<n := by
  intro x real
  apply Classical.byContradiction
  intro later
  have alive := A.inventory.mpr (show A.Live x x from ⟨real,Nat.le_refl _⟩)
  rw [ended x (by omega)] at alive
  contradiction

/-- One arm with any actual sequence of cutoffs has linear total cost,
including true admissions. -/
theorem balanced_wordCost (w : List Command) (h : Balanced 0 w) :
    wordCost 0 [] w ≤ (DequeArm.Arm.scanCoefficient+1)*w.length := by
  obtain ⟨A,start,ended,code⟩ := h.has_arm
  have receipt := word_receipt A 0 w (by simpa using code)
  have reset : A.profile 0=[] := by simp [Arm.profile,start]
  simp only [reset,Nat.zero_add] at receipt
  have work := A.touches_linear w.length (completed A _ ended)
  have adm (v : List Command) : admissions v≤v.length := by
    induction v with
    | nil => exact Nat.le_refl _
    | cons c v ih =>
      cases c <;> simp [admissions,Command.admission] at ih ⊢ <;> omega
  have count := adm w
  rw [receipt,Nat.add_mul,Nat.one_mul]
  omega

theorem normalized_bound : NormalizedBound (2*DequeArm.Arm.scanCoefficient+1) := by
  intro p fresh _legal _clock owned
  obtain ⟨a,b,la,lb,ba,bb,admit,cost⟩ := clocked_words p fresh owned
  obtain ⟨A,aStart,aEnd,aCode⟩ := ba.has_arm
  obtain ⟨B,bStart,bEnd,bCode⟩ := bb.has_arm
  have left := word_receipt A 0 a (by simpa using aCode)
  have right := word_receipt B 0 b (by simpa using bCode)
  have resetA : A.profile 0=[] := by simp [Arm.profile,aStart]
  have resetB : B.profile 0=[] := by simp [Arm.profile,bStart]
  simp only [resetA,la,Nat.zero_add] at left
  simp only [resetB,lb,Nat.zero_add] at right
  rw [cost,left,right]
  have both := A.pair_touches_linear B p.length (admissions a+admissions b) admit
    (completed A _ (la ▸ aEnd)) (completed B _ (lb ▸ bEnd))
  omega

end DequeTwoShore
