import Splay.RelaxedCohortRounds
import Splay.SlotCounting

namespace DequeSplay.Relaxed.Cohort
open Forest
noncomputable section
variable {κ : Nat}

theorem release_donor (H : Trace κ) (p : Nat) : (release H p).donor=p := by
  unfold release; split <;> rfl

theorem names_length (H : Trace κ) {p : Nat} (valid : p<H.n) :
    (names H p p).length = ((Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)).card := by
  classical
  let E := (Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)
  let f := fun e : H.Receipt => (e.acquire,e.target)
  have nd : (acquisitions H p p).Nodup := (chrono H p p (Nat.le_of_lt valid)).imp
    (fun {a b} lt eq=>Nat.ne_of_lt lt (congrArg Prod.fst eq))
  have same : (acquisitions H p p).toFinset = E.image f := by
    ext pair
    obtain ⟨v,y⟩ := pair
    constructor
    · intro m
      obtain ⟨e,d,t,a⟩ := of_mem_receipt valid (List.mem_toFinset.mp m)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,by simp [f,t,a]⟩
    · intro m
      obtain ⟨e,inside,equal⟩ := Finset.mem_image.mp m
      have a : e.acquire=v := congrArg Prod.fst equal
      have t : e.target=y := congrArg Prod.snd equal
      have d := (Finset.mem_filter.mp inside).2
      exact List.mem_toFinset.mpr (by simpa only [d,a,t] using receipt_mem e)
  rw [names,List.length_map,←List.toFinset_card_of_nodup nd,same]
  apply Finset.card_image_of_injOn
  intro a ma b mb eq
  exact a.same_pair b ((Finset.mem_filter.mp ma).2.trans (Finset.mem_filter.mp mb).2.symm)
    (congrArg Prod.snd eq)

theorem release_children (H : Trace κ) {p : Nat} (valid : p<H.n) :
    (release H p).children.length =
      ((Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)).card := by
  classical
  by_cases pop : H.op p=.pop p
  · simp only [release,dite_eq_left (And.intro valid pop),releaseOf]
    exact names_length H valid
  · have none : ((Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e m
      have same := (Finset.mem_filter.mp m).2
      exact pop (same ▸ receipt_donor_pop e)
    simp [release, valid,pop,none]


namespace Follow
variable {H : Trace κ} {s : Nat} {seed : List Nat} (F : Follow H s seed)

theorem after_rounds_weight (R : Finset Nat) (sub : ∀t∈R,t∈F.dates) (v : Nat)
    (earlier : ∀t∈R,t < v) (sv : s ≤ v) (valid : v≤H.n) :
    2^R.card*SplayDefect.weight (κ+1) (F.members v).length ≤
      2^(κ+2)*seed.length := by
  classical
  induction R using Finset.induction_on_max generalizing v with
  | empty =>
    have le := (F.shrinks (u:=s) (by omega) sv valid).length_le
    rw [F.initial] at le
    simpa using (SplayDefect.weight_upper (κ+1) (F.members v).length).trans
      (Nat.mul_le_mul_left (2^(κ+2)) le)
  | insert x rest past ih =>
    have new : x∉rest := fun mem=>Nat.lt_irrefl _ (past x mem)
    have atX := sub x (Finset.mem_insert_self _ _)
    have good := F.mem_dates.mp atX
    have more := ih (fun t mem=>sub t (Finset.mem_insert_of_mem mem))
      x past good.2.1 (by omega)
    obtain ⟨decr,balance⟩:=F.size_between atX (earlier x (Finset.mem_insert_self _ _)) valid
    have half:=SplayDefect.weight_halves decr balance
    rw [Finset.card_insert_of_notMem new,Nat.pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ half).trans more

theorem after_rounds (R : Finset Nat) (sub : ∀t∈R,t∈F.dates) (v : Nat)
    (earlier : ∀t∈R,t < v) (sv : s ≤ v) (valid : v≤H.n) :
    2^R.card*(F.members v).length ≤ 2^(κ+2)*seed.length :=
  (Nat.mul_le_mul_left _ (SplayDefect.weight_lower _ _)).trans
    (F.after_rounds_weight R sub v earlier sv valid)

private theorem log_shift (d m : Nat) (pos : 0 < m) : (2^d*m).log2 = d+m.log2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have nz : 2^d*m≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos _) pos)
    rw [pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc,Nat.log2_two_mul nz,ih]
    omega

theorem count_dates (R : Finset Nat) (sub : ∀t∈R,t∈F.dates) :
    R.card ≤ (κ+2)+1+Nat.log2 (1+seed.length) := by
  classical
  rcases R.eq_empty_or_nonempty with rfl|present
  · simp
  let m (t : Nat) := SplayDefect.weight (κ+1) (F.members t).length
  have pos (t) (mt : t∈R) : 1 ≤ m t := by
    have enough := (F.mem_dates.mp (sub t mt)).2.2.1
    exact (show 1≤(F.members t).length by omega).trans (SplayDefect.weight_lower ..)
  have small:=SplaySlotCount.positive_halving (m:=m) pos (fun u hu v hv uv=>
    let h:=F.size_between (sub _ hu) uv (F.mem_dates.mp (sub _ hv)).1.le
    SplayDefect.weight_halves h.1 h.2) present
  have atMin:=F.mem_dates.mp (sub _ (R.min'_mem present))
  have limit:=(F.shrinks (u:=s) (by omega) atMin.2.1 atMin.1.le).length_le
  rw [F.initial] at limit
  have powBound: 2^(R.card-1)≤2^(κ+2)*(1+seed.length) :=
    small.trans ((SplayDefect.weight_upper _ _).trans (Nat.mul_le_mul_left _ (by omega)))
  have high:= (Nat.le_log2 (k:=R.card-1) (n:=2^(κ+2)*(1+seed.length)) (by positivity)).mpr powBound
  rw [log_shift _ _ (by omega)] at high
  omega

theorem count_rounds : F.dates.length≤(κ+2)+1+Nat.log2 (1+seed.length) := by
  classical
  have nodup : F.dates.Nodup := List.Nodup.filter _ List.nodup_range
  have h:=F.count_dates F.dates.toFinset (fun t mt=>List.mem_toFinset.mp mt)
  simpa only [List.toFinset_card_of_nodup nodup] using h
end Follow

theorem release_round_count (H : Trace κ) (p : Nat) :
    (release H p).rounds.length≤(κ+2)+1+Nat.log2 (1+(release H p).children.length) := by
  classical
  unfold release
  split
  · rename_i h
    simpa only [releaseOf,List.length_map] using (track H p h.1 h.2).count_rounds
  · simp

end
end DequeSplay.Relaxed.Cohort
