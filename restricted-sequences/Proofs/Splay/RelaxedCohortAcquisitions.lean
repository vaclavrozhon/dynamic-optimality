import Splay.RelaxedCohortFollow
import Splay.CohortAcquisitions

/-! The donor's acquisition list is computed from actual pairing and
promotion events. Each retained label has its acquisition date and has
experienced no later FAR event on that target. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open DequeSplay.Cohort (grants clears clears_iff grants_mem grants_empty)
open Forest

def acquisitions (H : Trace κ) (p : Nat) : Nat→List (Nat×Nat)
  | 0 => []
  | t+1 => ((acquisitions H p t).filter (fun v=>!(clears (H.op t) v.2))) ++ grants p t (H.pairs t)

theorem acquisition_mem (H : Trace κ) {i p y t : Nat} :
    (i,y)∈acquisitions H p t ↔ i<t ∧ H.Capture i p y ∧
      ∀v,i<v → v<t → ¬(H.op v).Far y := by
  induction t with
  | zero => simp [acquisitions]
  | succ t ih =>
    simp only [acquisitions,List.mem_append,List.mem_filter,Bool.not_eq_true',grants_mem,ih]
    constructor
    · rintro (⟨⟨lo,cap,prev⟩,nop⟩|⟨rfl,cap⟩)
      · refine ⟨by omega,cap,?_⟩
        intro v iv vt
        by_cases eq : v=t
        · subst v
          intro far
          rw [(clears_iff _ _).mpr far] at nop
          contradiction
        · exact prev v iv (by omega)
      · exact ⟨by omega,cap,by omega⟩
    · rintro ⟨it,pair,none⟩
      by_cases eq : i=t
      · subst i; exact .inr ⟨rfl,pair⟩
      · refine .inl ⟨⟨by omega,pair,fun v iv vt=>none v iv (by omega)⟩,?_⟩
        cases yes : clears (H.op t) y
        · rfl
        · exact (none t (by omega) (by omega) ((clears_iff _ _).mp yes)).elim

theorem ledger_absent {H : Trace κ} {p t : Nat} (valid : t≤H.n) (early : t≤p)
    (no : p∉(H.atTime t).labels) : acquisitions H p t=[] := by
  cases eq : acquisitions H p t with
  | nil => rfl
  | cons head rest =>
    obtain ⟨v,y⟩ := head
    have m : (v,y)∈acquisitions H p t := by rw [eq]; exact List.mem_cons_self
    have h := (acquisition_mem H).mp m
    have donor := ((H.capture_path h.2.1).interior (H.ordered v (by omega))).1
    exact (no (H.survives_until (Nat.le_of_lt h.1) valid (root_mem donor) early)).elim

theorem bounded_grants (m : SpineMatch) (ord : m.before.Ordered) (p v : Nat) :
    (grants p v m.links).length≤1 := by
  induction m with
  | done => simp [SpineMatch.links,grants]
  | single a A m ih =>
    exact ih ((List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1)
  | pair a A b B m ih =>
    obtain ⟨lower,sorted⟩:=List.pairwise_cons.mp ord
    obtain ⟨_,others,_⟩:=List.pairwise_append.mp sorted
    obtain ⟨_,after⟩:=List.pairwise_cons.mp others
    have sub: m.before.Ordered := (List.pairwise_append.mp after).2.1
    by_cases eq : a=p
    · subst a
      have blank : grants p v m.links=[] := grants_empty (by
        intro y linked
        have active:=root_mem (m.links_inputs p y linked).1
        exact Nat.lt_irrefl p (lower p (by simp [SpineMatch.before,labels,active])))
      simp [SpineMatch.links,grants,blank]
    · simpa [SpineMatch.links,grants,eq] using ih sub

theorem grants_at (H : Trace κ) (p t : Nat) (valid : t<H.n) : (grants p t (H.pairs t)).length≤1 := by
  have op:=H.step t valid
  generalize old : H.atTime t=s at op
  generalize what : H.op t=o at op
  generalize after : H.atTime (t+1)=b at op
  generalize event : H.pairs t=L at op ⊢
  cases op with
  | push | pushMax | shift => simp [grants]
  | pop K m _ =>
    have ord:= H.ordered t (by omega)
    rw [old] at ord
    exact bounded_grants m ((List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1) p t

theorem chrono (H : Trace κ) (p t : Nat) (valid : t≤H.n) :
    (acquisitions H p t).Pairwise (fun a b=>a.1<b.1) := by
  induction t with
  | zero => simp [acquisitions]
  | succ t ih =>
    apply List.pairwise_append.mpr
    refine ⟨(ih (by omega)).filter _,?_,?_⟩
    · cases eq : grants p t (H.pairs t) with
      | nil => simp
      | cons head tail =>
        have short := grants_at H p t (by omega)
        rw [eq] at short
        have emp : tail=[] := List.length_eq_zero_iff.mp (by simpa using short)
        simp [emp]
    · rintro ⟨i,x⟩ earlier ⟨j,y⟩ later
      have a := (acquisition_mem H).mp (List.mem_filter.mp earlier).1
      have b := (grants_mem.mp later).1
      omega

end DequeSplay.Relaxed.Cohort
