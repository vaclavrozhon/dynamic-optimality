import Splay.PassiveExit
import Splay.RelaxedCohortYoungWindow
namespace DequeSplay.Relaxed.Cohort
open Forest CohortBudget
variable {κ : Nat}
noncomputable section
open Classical

def paidReleaseOf (H : Trace κ) (p : Nat) (v : p<H.n) (op : H.op p=.pop p) : Release :=
  let F:=track H p v op
  ⟨p,names H p p,F.paidDates.map F.activeRound⟩

def paidRelease (H : Trace κ) (p : Nat) : Release :=
  if active : p<H.n ∧ H.op p=.pop p then paidReleaseOf H p active.1 active.2 else ⟨p,[],[]⟩

@[simp] theorem paid_release_donor (H : Trace κ) (p : Nat) : (paidRelease H p).donor=p := by
  unfold paidRelease; split <;> rfl

@[simp] theorem paid_release_children (H : Trace κ) (p : Nat) :
    (paidRelease H p).children=(release H p).children := by
  unfold paidRelease release; split <;> rfl

theorem paid_release_rounds {q : Nat} (H : Trace κ) (width : H.PaidWidth q) (p : Nat) :
    (paidRelease H p).rounds.length≤(q+2)+1+Nat.log2 (1+(paidRelease H p).children.length) := by
  by_cases active : p<H.n ∧ H.op p=.pop p
  · simpa only [paidRelease,dite_eq_left active,paidReleaseOf,List.length_map] using
      (track H p active.1 active.2).paid_count_rounds width
  · simp [paidRelease,active]

theorem paid_ordinary_in_release {H : Trace κ} {o : OwnerStep} (v : o.old<H.n)
    (pop : H.op o.old=.pop o.old) {t}
    (date : t∈(track H o.old v pop).dates) (m : (o.next,o.target)∈((track H o.old v pop).activeRound t).ordinary) :
    o∈(paidRelease H o.old).ordinary := by
  have yes : o.old<H.n ∧ H.op o.old=.pop o.old := ⟨v,pop⟩
  simp only [paidRelease,dite_eq_left yes,paidReleaseOf,Release.ordinary]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨t,ordinary_paid date m,rfl⟩,
    List.mem_map.mpr ⟨(o.next,o.target),m,by cases o; rfl⟩⟩

namespace Follow
variable {H : Trace κ} {s : Nat} {seed : List Nat} {q : Nat} (F : Follow H s seed)

def paidEarly (q a : Nat) := F.paidDates.take (a+(q+2))

def paidCut (q a : Nat) := (F.paidDates.drop (a+(q+2))).headD H.n

theorem paid_dates_order : F.paidDates.Pairwise (·<·) := (List.pairwise_lt_range.filter _).filter _

theorem paid_window (a : Nat) :
    (∀t,t∈F.paidEarly q a ↔ t∈F.paidDates ∧ t<F.paidCut q a) ∧
    F.paidCut q a≤H.n ∧ (F.paidCut q a=H.n ∨
      (F.paidEarly q a).length=a+(q+2) ∧ F.paidCut q a∈F.paidDates) := by
  have eq : F.paidEarly q a++F.paidDates.drop (a+(q+2))=F.paidDates := List.take_append_drop ..
  have sorted := F.paid_dates_order
  cases tail : F.paidDates.drop (a+(q+2)) with
  | nil =>
    have same : F.paidEarly q a=F.paidDates := by simpa [tail] using eq
    have bound : F.paidCut q a=H.n := by simp [paidCut,tail]
    rw [same,bound]
    exact ⟨fun t=>⟨fun m=>⟨m,(F.mem_dates.mp (F.paid_mem.mp m).1).1⟩,And.left⟩,by omega,.inl rfl⟩
  | cons u us =>
    rw [tail] at eq
    have split := List.pairwise_append.mp (eq ▸ sorted : (F.paidEarly q a++u::us).Pairwise (·<·))
    have bound : F.paidCut q a=u := by simp [paidCut,tail]
    rw [bound]
    have first : u∈F.paidDates := eq ▸ (List.mem_append_right _ (show u∈u::us from List.mem_cons_self))
    have lengthy : (F.paidEarly q a).length=a+(q+2) := by
      have l := congrArg List.length tail
      simp only [List.length_drop,List.length_cons] at l
      simp [paidEarly,List.length_take,Nat.min_eq_left (show a+(q+2)≤F.paidDates.length by omega)]
    refine ⟨fun t=>⟨fun m=>⟨eq ▸ List.mem_append_left _ m,split.2.2 t m u List.mem_cons_self⟩,?_⟩,
      Nat.le_of_lt (F.mem_dates.mp (F.paid_mem.mp first).1).1,.inr ⟨lengthy,first⟩⟩
    rintro ⟨m,lo⟩
    rw [← eq] at m
    rcases List.mem_append.mp m with yes|no
    · exact yes
    · rcases List.mem_cons.mp no with rfl|later
      · omega
      · have := (List.pairwise_cons.mp split.2.1).1 _ later; omega

theorem paid_early_length (a : Nat) : (F.paidEarly q a).length≤a+(q+2) := by
  simp [paidEarly,List.length_take]

theorem paid_cut_size (w : H.PaidWidth q) (a : Nat) (start : s≤H.n) :
    (F.members (F.paidCut q a)).length ≤ seed.length/2^a := by
  obtain ⟨earlier,bound,endEq|⟨exactly,active⟩⟩ := F.paid_window (q:=q) a
  · have no : F.members H.n=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      have real := (F.placed H.n start (by omega)).alive m
      simp [H.finish,Forest.labels] at real
    simp [endEq,no]
  · let R := (F.paidEarly q a).toFinset
    have card : R.card=a+(q+2) := (List.toFinset_card_of_nodup
      ((List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range) : F.paidDates.Nodup).sublist (List.take_sublist ..))).trans exactly
    have short := F.paid_after w R (fun t m=>(earlier t).mp (List.mem_toFinset.mp m) |>.1) (F.paidCut q a)
      (fun t m=>(earlier t).mp (List.mem_toFinset.mp m) |>.2) (F.mem_dates.mp (F.paid_mem.mp active).1).2.1 bound
    rw [card] at short
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [Nat.pow_add,Nat.mul_comm (2^a) (2^(q+2)),Nat.mul_assoc] at short
    have paid:=(Nat.le_of_mul_le_mul_left short (Nat.two_pow_pos _))
    simpa [Nat.mul_comm] using paid

end Follow
end
end DequeSplay.Relaxed.Cohort
