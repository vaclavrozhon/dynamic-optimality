import Splay.CohortRealRounds
import Splay.SlotCounting

/-! Every genuine multiple-member active round halves the remaining
excess over one, even when arbitrary parked intervals intervene. -/
namespace DequeSplay.Cohort
namespace Follow
variable {H : Trace} {s : Nat} {seed : List Nat} (F : Follow H s seed)

theorem half_between {u v : Nat} (one : u∈F.dates) (uv : u<v) (valid : v≤H.n) :
    2*((F.members v).length-1) ≤ (F.members u).length-1 := by
  have ds := F.mem_dates.mp one
  obtain ⟨pre,post,_,next⟩ := F.date_path one
  have shrink := (F.shrinks (show s≤u+1 by omega) (show u+1≤v by omega) valid).length_le
  rw [next] at shrink
  have short := (keep_bounds (advance false pre) (F.members u)).2
  omega

theorem after_rounds (R : Finset Nat) (sub : ∀t∈R,t∈F.dates) (v : Nat)
    (earlier : ∀t∈R,t<v) (sv : s≤v) (valid : v≤H.n) :
    2^R.card*((F.members v).length-1) ≤ seed.length-1 := by
  classical
  induction R using Finset.induction_on_max generalizing v with
  | empty =>
    have le := (F.shrinks (u:=s) (by omega) sv valid).length_le
    rw [F.initial] at le; simp; omega
  | insert x rest past ih =>
    have new : x∉rest := fun mem=>Nat.lt_irrefl _ (past x mem)
    have atX := sub x (Finset.mem_insert_self _ _)
    have good := F.mem_dates.mp atX
    have more := ih (fun t mem=>sub t (Finset.mem_insert_of_mem mem))
      x past good.2.1 (by omega)
    have half := F.half_between atX (earlier x (Finset.mem_insert_self _ _)) valid
    rw [Finset.card_insert_of_notMem new,Nat.pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ half).trans more

theorem count_dates (R : Finset Nat) (sub : ∀t∈R,t∈F.dates) :
    R.card ≤ 1+Nat.log2 (1+seed.length) := by
  classical
  rcases R.eq_empty_or_nonempty with rfl|present
  · simp
  let m (t : Nat) := (F.members t).length-1
  have pos (t) (mt : t∈R) : 1 ≤ m t := by
    have enough := (F.mem_dates.mp (sub t mt)).2.2.1
    dsimp [m]; omega
  have small := SplaySlotCount.positive_halving (m:=m) pos (fun u hu v hv uv=>
    F.half_between (sub u hu) uv (Nat.le_of_lt (F.mem_dates.mp (sub v hv)).1)) present
  have first := F.mem_dates.mp (sub _ (R.min'_mem present))
  have shrink := (F.shrinks (u:=s) (v:=R.min' present) (by omega) first.2.1 (by omega)).length_le
  rw [F.initial] at shrink
  have power : 2^(R.card-1) ≤ 1+seed.length := by dsimp [m] at small; omega
  have exponent := Nat.le_log2 (k:=R.card-1) (n:=1+seed.length) (by omega) |>.mpr power
  omega

theorem count_rounds : F.dates.length≤1+Nat.log2 (1+seed.length) := by
  classical
  have nodup : F.dates.Nodup := List.Nodup.filter _ List.nodup_range
  have h := F.count_dates F.dates.toFinset (fun t mt=>List.mem_toFinset.mp mt)
  simpa only [List.toFinset_card_of_nodup nodup] using h

end Follow

theorem release_round_count (H : Trace) (p : Nat) :
    (release H p).rounds.length≤1+Nat.log2 (1+(release H p).children.length) := by
  classical
  unfold release
  split
  · rename_i h
    simpa only [releaseOf,List.length_map] using (track H p h.1 h.2).count_rounds
  · simp

end DequeSplay.Cohort
