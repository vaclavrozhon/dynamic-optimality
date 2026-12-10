import Splay.RelaxedCohortCounts

/-! Stop just before the first true multi-member round past the young
prefix. The surviving names at that cut have size one plus the
geometrically thinned initial inventory. -/
namespace DequeSplay.Relaxed.Cohort.Follow
variable {κ : Nat} {H : Trace κ} {s : Nat} {seed : List Nat} (F : Follow H s seed)

noncomputable def earlyDates (a : Nat) := F.dates.take (a+(κ+2))

noncomputable def cutoff (a : Nat) := (F.dates.drop (a+(κ+2))).headD H.n

theorem dates_order : F.dates.Pairwise (·<·) := List.pairwise_lt_range.filter _

theorem young_window (a : Nat) :
    (∀t,t∈F.earlyDates a ↔ t∈F.dates ∧ t<F.cutoff a) ∧
    F.cutoff a≤H.n ∧ (F.cutoff a=H.n ∨
      (F.earlyDates a).length=a+(κ+2) ∧ F.cutoff a∈F.dates) := by
  have eq : F.earlyDates a++F.dates.drop (a+(κ+2))=F.dates := List.take_append_drop ..
  have sorted := F.dates_order
  cases tail : F.dates.drop (a+(κ+2)) with
  | nil =>
    have same : F.earlyDates a=F.dates := by simpa [tail] using eq
    have bound : F.cutoff a=H.n := by simp [cutoff,tail]
    rw [same,bound]
    exact ⟨fun t=>⟨fun m=>⟨m,(F.mem_dates.mp m).1⟩,And.left⟩,by omega,.inl rfl⟩
  | cons u us =>
    rw [tail] at eq
    have split := List.pairwise_append.mp (eq ▸ sorted : (F.earlyDates a++u::us).Pairwise (·<·))
    have bound : F.cutoff a=u := by simp [cutoff,tail]
    rw [bound]
    have first : u∈F.dates := eq ▸ (List.mem_append_right _ (show u∈u::us from List.mem_cons_self))
    have lengthy : (F.earlyDates a).length=a+(κ+2) := by
      have l := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at l
      simp [earlyDates,List.length_take,Nat.min_eq_left (show a+(κ+2)≤F.dates.length by omega)]
    refine ⟨fun t=>⟨fun m=>⟨eq ▸ List.mem_append_left _ m,split.2.2 t m u List.mem_cons_self⟩,?_⟩,
      Nat.le_of_lt (F.mem_dates.mp first).1,.inr ⟨lengthy,first⟩⟩
    rintro ⟨m,lo⟩
    rw [← eq] at m
    rcases List.mem_append.mp m with yes|no
    · exact yes
    · rcases List.mem_cons.mp no with rfl|later
      · omega
      · have := (List.pairwise_cons.mp split.2.1).1 _ later; omega

theorem early_length (a : Nat) : (F.earlyDates a).length≤a+(κ+2) := by
  simp [earlyDates,List.length_take]

theorem cutoff_size (a : Nat) (start : s≤H.n) :
    (F.members (F.cutoff a)).length ≤ seed.length/2^a := by
  obtain ⟨earlier,bound,endEq|⟨exactly,active⟩⟩ := F.young_window a
  · have no : F.members H.n=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      have real := (F.placed H.n start (by omega)).alive m
      simp [H.finish,Forest.labels] at real
    simp [endEq,no]
  · let R := (F.earlyDates a).toFinset
    have card : R.card=a+(κ+2) := (List.toFinset_card_of_nodup
      ((List.Nodup.filter _ List.nodup_range : F.dates.Nodup).sublist (List.take_sublist ..))).trans exactly
    have short := F.after_rounds R (fun t m=>(earlier t).mp (List.mem_toFinset.mp m) |>.1) (F.cutoff a)
      (fun t m=>(earlier t).mp (List.mem_toFinset.mp m) |>.2) (F.mem_dates.mp active).2.1 bound
    rw [card] at short
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [Nat.pow_add,Nat.mul_comm (2^a) (2^(κ+2)),Nat.mul_assoc] at short
    have paid:=(Nat.le_of_mul_le_mul_left short (Nat.two_pow_pos _))
    simpa [Nat.mul_comm] using paid

end DequeSplay.Relaxed.Cohort.Follow
