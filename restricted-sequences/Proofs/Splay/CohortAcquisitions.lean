import Splay.CohortTheft

/-! The donor's acquisition list is computed from actual pairing and
promotion events. Each retained label has its acquisition date and has
experienced no later FAR event on that target. -/
namespace DequeSplay.Cohort
open Forest

def grants (p v : Nat) : List (Nat×Nat) → List (Nat×Nat)
  | [] => []
  | (x,y)::tail => if x=p then (v,y)::grants p v tail else grants p v tail

def clears (a : Op) (z : Nat) : Bool :=
  match a with
  | .shift x | .pushMax x => x==z
  | _ => false

theorem clears_iff (a : Op) (z : Nat) : clears a z = true ↔ a.Far z := by
  cases a <;> simp [clears,Op.Far]

theorem grants_mem {i y p v : Nat} {L : List (Nat×Nat)} :
    (i,y)∈grants p v L ↔ i=v ∧ (p,y)∈L := by
  induction L with
  | nil => simp [grants]
  | cons head tail ih =>
    rcases head with ⟨x,z⟩
    by_cases eq : x=p
    · subst x; simp [grants,ih]; grind
    · simp [grants,eq,ih]; grind

def acquisitions (H : Trace) (p : Nat) : Nat→List (Nat×Nat)
  | 0 => []
  | t+1 => ((acquisitions H p t).filter (fun v=>!(clears (H.op t) v.2))) ++ grants p t (H.pairs t)

theorem acquisition_mem (H : Trace) {i p y t : Nat} :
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

theorem ledger_absent {H : Trace} {p t : Nat} (valid : t≤H.n) (early : t≤p)
    (no : p∉(H.atTime t).labels) : acquisitions H p t=[] := by
  cases eq : acquisitions H p t with
  | nil => rfl
  | cons head rest =>
    obtain ⟨v,y⟩ := head
    have m : (v,y)∈acquisitions H p t := by rw [eq]; exact List.mem_cons_self
    have h := (acquisition_mem H).mp m
    have donor := ((H.capture_path h.2.1).interior (H.ordered v (by omega))).1
    exact (no (H.survives_until (Nat.le_of_lt h.1) valid (root_mem donor) early)).elim

theorem grants_empty {p t : Nat} {L : List (Nat×Nat)} (no : ∀y,(p,y)∉L) : grants p t L=[] := by
  cases eq : grants p t L with
  | nil => rfl
  | cons head rest =>
    obtain ⟨v,y⟩ := head
    have mem : (v,y)∈grants p t L := by rw [eq]; simp
    exact (no y (grants_mem.mp mem).2).elim

theorem bounded_grants (s : Forest) (ord : s.Ordered) (p v : Nat) :
    (grants p v s.links).length≤1 := by
  induction s using pairOff.induct with
  | case1 => simp [links,grants]
  | case2 => simp [links,grants]
  | case3 a A b B rs ih =>
    obtain ⟨lower,sorted⟩ := List.pairwise_cons.mp ord
    obtain ⟨_,others,_⟩ := List.pairwise_append.mp sorted
    obtain ⟨_,sorted'⟩ := List.pairwise_cons.mp others
    have oRs := (List.pairwise_append.mp sorted').2.1
    by_cases eq : a=p
    · subst a
      have nilTail : grants p v rs.links=[] := grants_empty (by
        intro y link
        have pr := (rs.links_inputs p y link).1
        have ll := lower p (by simp [labels,root_mem pr])
        omega)
      simp [links,grants,nilTail]
    · simpa [links,grants,eq] using ih oRs

theorem grants_at (H : Trace) (p t : Nat) (valid : t<H.n) : (grants p t (H.pairs t)).length≤1 := by
  cases op : H.op t <;> simp [Trace.pairs,op,grants]
  case pop x =>
    have st := H.step t valid
    rw [op] at st
    obtain ⟨_,K,rs,eq,_⟩ := st.next_pop
    have ord := H.ordered t (by omega)
    rw [eq] at ord ⊢
    exact bounded_grants rs ((List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1) p t

theorem chrono (H : Trace) (p t : Nat) (valid : t≤H.n) :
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

end DequeSplay.Cohort
