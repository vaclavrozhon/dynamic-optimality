import Splay.PassiveLag
import Splay.RelaxedCohortCounts

/-! The actual canonical release is unchanged throughout a passive splice, apart
from its possible dying source. Only dates realizing a pair enter the clock. -/
namespace DequeSplay.Relaxed.Cohort
open Forest
noncomputable section
open Classical
variable {κ q : Nat} {H : Trace κ} {s : Nat} {seed : List Nat}

namespace Follow
variable (F : Follow H s seed)

def paidDates := F.dates.filter fun t=>decide ((H.pairs t)≠[])

theorem paid_mem {t} : t∈F.paidDates ↔ t∈F.dates ∧ H.pairs t≠[] := by simp [paidDates]

theorem paid_balance (width : H.PaidWidth q) {t} (inTime : t∈F.paidDates) :
    2*(F.members (t+1)).length ≤ (F.members t).length+q+1 := by
  obtain ⟨active,pairs⟩:=F.paid_mem.mp inTime
  obtain ⟨valid,start,_,⟨pop,_⟩,_⟩:=F.mem_dates.mp active
  obtain ⟨pre,post,path⟩:=(F.date_path active).1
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

theorem paid_between (width : H.PaidWidth q) {u v : Nat} (one : u∈F.paidDates) (uv : u<v)
    (valid : v≤H.n) :
    (F.members v).length < (F.members u).length ∧
    2*(F.members v).length ≤ (F.members u).length+(q+1) := by
  have inD:=(F.paid_mem.mp one).1
  have earlier:=(F.mem_dates.mp inD).2.1
  have sh:=(F.shrinks (u:=u+1) (by omega) (by omega) valid).length_le
  have fee:=F.paid_balance width one
  exact ⟨(F.size_between inD uv valid).1,by omega⟩

theorem paid_after_weight (width : H.PaidWidth q) (R : Finset Nat) (sub : ∀t∈R,t∈F.paidDates) (v : Nat)
    (earlier : ∀t∈R,t < v) (sv : s ≤ v) (valid : v≤H.n) :
    2^R.card*SplayDefect.weight (q+1) (F.members v).length ≤
      2^(q+2)*seed.length := by
  classical
  induction R using Finset.induction_on_max generalizing v with
  | empty =>
    have le := (F.shrinks (u:=s) (by omega) sv valid).length_le
    rw [F.initial] at le
    simpa using (SplayDefect.weight_upper (q+1) (F.members v).length).trans
      (Nat.mul_le_mul_left (2^(q+2)) le)
  | insert x rest past ih =>
    have new : x∉rest := fun mem=>Nat.lt_irrefl _ (past x mem)
    have atX := sub x (Finset.mem_insert_self _ _)
    have good := F.mem_dates.mp (F.paid_mem.mp atX).1
    have more := ih (fun t mem=>sub t (Finset.mem_insert_of_mem mem))
      x past good.2.1 (by omega)
    obtain ⟨decr,balance⟩:=F.paid_between width atX (earlier x (Finset.mem_insert_self _ _)) valid
    have half:=SplayDefect.weight_halves decr balance
    rw [Finset.card_insert_of_notMem new,Nat.pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ half).trans more

theorem paid_after (width : H.PaidWidth q) (R : Finset Nat) (sub : ∀t∈R,t∈F.paidDates) (v : Nat)
    (earlier : ∀t∈R,t < v) (sv : s ≤ v) (valid : v≤H.n) :
    2^R.card*(F.members v).length ≤ 2^(q+2)*seed.length :=
  (Nat.mul_le_mul_left _ (SplayDefect.weight_lower _ _)).trans
    (F.paid_after_weight width R sub v earlier sv valid)

private theorem log_shift (d m : Nat) (pos : 0 < m) : (2^d*m).log2 = d+m.log2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have nz : 2^d*m≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos _) pos)
    rw [pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc,Nat.log2_two_mul nz,ih]
    omega

theorem paid_count_dates (width : H.PaidWidth q) (R : Finset Nat) (sub : ∀t∈R,t∈F.paidDates) :
    R.card ≤ (q+2)+1+Nat.log2 (1+seed.length) := by
  classical
  rcases R.eq_empty_or_nonempty with rfl|present
  · simp
  let m (t : Nat) := SplayDefect.weight (q+1) (F.members t).length
  have pos (t) (mt : t∈R) : 1 ≤ m t := by
    have enough := (F.mem_dates.mp (F.paid_mem.mp (sub t mt)).1).2.2.1
    exact (show 1≤(F.members t).length by omega).trans (SplayDefect.weight_lower ..)
  have small:=SplaySlotCount.positive_halving (m:=m) pos (fun u hu v hv uv=>
    let h:=F.paid_between width (sub _ hu) uv (F.mem_dates.mp (F.paid_mem.mp (sub _ hv)).1).1.le
    SplayDefect.weight_halves h.1 h.2) present
  have atMin:=F.mem_dates.mp (F.paid_mem.mp (sub _ (R.min'_mem present))).1
  have limit:=(F.shrinks (u:=s) (by omega) atMin.2.1 atMin.1.le).length_le
  rw [F.initial] at limit
  have powBound: 2^(R.card-1)≤2^(q+2)*(1+seed.length) :=
    small.trans ((SplayDefect.weight_upper _ _).trans (Nat.mul_le_mul_left _ (by omega)))
  have high:= (Nat.le_log2 (k:=R.card-1) (n:=2^(q+2)*(1+seed.length)) (by positivity)).mpr powBound
  rw [log_shift _ _ (by omega)] at high
  omega

theorem paid_count_rounds (width : H.PaidWidth q) : F.paidDates.length≤(q+2)+1+Nat.log2 (1+seed.length) := by
  classical
  have nodup : F.paidDates.Nodup := List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)
  have h:=F.paid_count_dates width F.paidDates.toFinset (fun t mt=>List.mem_toFinset.mp mt)
  simpa only [List.toFinset_card_of_nodup nodup] using h
end Follow
end
end DequeSplay.Relaxed.Cohort
