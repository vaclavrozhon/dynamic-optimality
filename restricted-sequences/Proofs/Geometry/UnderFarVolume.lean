import Geometry.UnderArm

/-! Linear total number of individual FAR touches in the time-indexed
normalized Greedy arm. A low surviving reverse record was already a reverse
record before the row. Only one surviving reverse record can have the new
stamp. Every far hit belonged to the old reverse records. -/
namespace DequeUnder.Arm
attribute [local instance] Classical.propDecidable
variable (A : DequeUnder.Arm)

/-- Full strict records in the order from the fixed center to the editable end. -/
def ReverseRecord (x t : Nat) := A.Live x t ∧ ∀ y, A.Live y t → x<y → A.before y t < A.before x t

noncomputable def farSky (t : Nat) := (A.keys t).filter (fun x=>decide (A.ReverseRecord x t))
noncomputable def farNames (t : Nat) := (A.keys t).filter (fun x=>decide (A.Far x t))
noncomputable def farDates (x T : Nat) := (List.range T).filter (fun t=>decide (A.Far x t))

@[simp] theorem farSky_mem {x t} : x∈A.farSky t ↔ A.ReverseRecord x t := by
  simp only [farSky,List.mem_filter,decide_eq_true_eq,A.inventory]
  exact ⟨And.right,fun h=>⟨h.1,h⟩⟩

@[simp] theorem farNames_mem {x t} : x∈A.farNames t ↔ A.Far x t := by
  simp only [farNames,List.mem_filter,decide_eq_true_eq,A.inventory]
  exact ⟨And.right,fun h=>⟨A.touch_live (Or.inr h),h⟩⟩

@[simp] theorem farDates_mem {x t T} : t∈A.farDates x T ↔ t<T ∧ A.Far x t := by
  simp [farDates]

theorem far_dates_nodup (x T : Nat) : (A.farDates x T).Nodup := List.filter_sublist.nodup List.nodup_range

private theorem keys_distinct (t : Nat) : (A.keys t).Nodup :=
  List.Pairwise.imp (fun h => Nat.ne_of_lt h) (A.sorted t)

private theorem old_sky {x t} (now : A.ReverseRecord x (t+1)) (low : A.before x (t+1) < t) :
    A.ReverseRecord x t ∧ ¬A.Touch x t := by
  have lowBirth := A.birth_le x (t+1)
  have dx := now.1.2
  have old : A.Live x t := ⟨by omega,by omega⟩
  have spare : ¬A.Touch x t := by
    intro hit
    have eq : A.before x (t+1)=t := by rw [A.update,ite_eq_left hit]
    omega
  have equal : A.before x (t+1)=A.before x t := by rw [A.update,ite_eq_right spare]
  refine ⟨⟨old,?_⟩,spare⟩
  intro y yl xy
  have later : A.Live y (t+1) := ⟨by have := yl.1; omega,by omega⟩
  have high := now.2 y later xy
  have mono := A.height_mono (x:=y) (Nat.le_succ t)
  change A.before y t ≤ A.before y (t+1) at mono
  omega

private theorem unique_new_sky {x y t} (sx : A.ReverseRecord x (t+1)) (sy : A.ReverseRecord y (t+1))
    (hx : ¬A.before x (t+1)<t) (hy : ¬A.before y (t+1)<t) : x=y := by
  have bx := A.fresh sx.1; have byy := A.fresh sy.1
  by_cases xy : x<y
  · have := sx.2 y sy.1 xy; omega
  · by_cases yx : y<x
    · have := sy.2 x sx.1 yx; omega
    · omega

/-- The skyline potential telescopes through a push, a true near pop, an
arbitrary-cut far scan, or an idle operation, with the same one unit fee. -/
theorem far_sky_step (t : Nat) :
    (A.farNames t).length+(A.farSky (t+1)).length ≤ (A.farSky t).length+1 := by
  let cold := (A.farSky (t+1)).filter (fun x => decide (A.before x (t+1)<t))
  have cm {x} : x∈cold ↔ A.ReverseRecord x (t+1) ∧ A.before x (t+1)<t := by simp [cold]
  have nd : (A.farSky (t+1)).Nodup := List.filter_sublist.nodup (A.keys_distinct _)
  have newBound : (A.farSky (t+1)).length ≤ cold.length+1 := by
    by_cases one : ∃x, A.ReverseRecord x (t+1) ∧ ¬A.before x (t+1)<t
    · obtain ⟨a,sa,ha⟩ := one
      have sub : A.farSky (t+1) ⊆ a::cold := by
        intro x mem
        have sx := A.farSky_mem.mp mem
        by_cases l : A.before x (t+1)<t
        · exact List.mem_cons_of_mem _ (cm.mpr ⟨sx,l⟩)
        · exact List.mem_cons.mpr (Or.inl (A.unique_new_sky sx sa l ha))
      simpa using nd.length_le_of_subset sub
    · have sub : A.farSky (t+1) ⊆ cold := by
        intro x mem
        have sx := A.farSky_mem.mp mem
        by_cases l : A.before x (t+1)<t
        · exact cm.mpr ⟨sx,l⟩
        · exact False.elim (one ⟨x,sx,l⟩)
      have := nd.length_le_of_subset sub; omega
  have distinct : (A.farNames t ++ cold).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.filter_sublist.nodup (A.keys_distinct t),List.filter_sublist.nodup nd,?_⟩
    intro x xf y yc same
    subst y
    obtain ⟨s,l⟩ := cm.mp yc
    exact (A.old_sky s l).2 (Or.inr (A.farNames_mem.mp xf))
  have sub : A.farNames t ++ cold ⊆ A.farSky t := by
    intro x xm
    rcases List.mem_append.mp xm with far | old
    · obtain ⟨_,_,xl,_,qual⟩ := A.farNames_mem.mp far
      exact A.farSky_mem.mpr ⟨xl,qual⟩
    · obtain ⟨s,l⟩ := cm.mp old
      exact A.farSky_mem.mpr (A.old_sky s l).1
  have mass := distinct.length_le_of_subset sub
  rw [List.length_append] at mass; omega

/-- Total actual far volume on the first T rows is at most T. -/
theorem far_volume (T : Nat) : ((List.range T).map (fun t => (A.farNames t).length)).sum +
    (A.farSky T).length ≤ T := by
  induction T with
  | zero =>
    have empty : A.farSky 0=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x h; have b := (A.farSky_mem.mp h).1.1; omega
    simp [empty]
  | succ T ih =>
    have step := A.far_sky_step T
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

private theorem sum_zip (xs : List Nat) (f g : Nat→Nat) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private theorem count_true (xs : List Nat) (p : Nat→Bool) :
    (xs.map (fun x=>if p x then 1 else 0)).sum=(xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h:p x <;> simp [h,ih] <;> omega

/-- The sum of actual per-key lifetime far counts over any distinct key
set and date prefix has an absolute unit price per operation. -/
theorem far_lifetime_volume (names : List Nat) (distinct : names.Nodup) (T : Nat) :
    (names.map (fun x=>(A.farDates x T).length)).sum ≤ T := by
  have bounded : (names.map (fun x=>(A.farDates x T).length)).sum ≤
      ((List.range T).map (fun t=>(A.farNames t).length)).sum := by
    induction T with
    | zero =>
      have zeroes : (names.map (fun _=>0)).sum=0 := by induction names <;> simp_all
      simpa [farDates] using zeroes
    | succ T ih =>
      have change : ∀x, (A.farDates x (T+1)).length =
          (A.farDates x T).length + (if A.Far x T then 1 else 0) := by
        intro x
        by_cases f : A.Far x T <;> simp [farDates,List.range_succ,f]
      rw [List.map_congr_left (fun x _=>change x),sum_zip]
      let p := fun x => decide (A.Far x T)
      have count := count_true names p
      change (names.map (fun x=>if decide (A.Far x T) then 1 else 0)).sum=(names.filter p).length at count
      simp only [decide_eq_true_eq] at count
      have sub : names.filter p⊆A.farNames T := by
        intro x yes
        exact A.farNames_mem.mpr (of_decide_eq_true (List.mem_filter.mp yes).2)
      have ndf : (names.filter p).Nodup := List.filter_sublist.nodup distinct
      have row := ndf.length_le_of_subset sub
      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
  have all := A.far_volume T
  omega

end DequeUnder.Arm
