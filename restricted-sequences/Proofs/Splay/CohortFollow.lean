import Splay.CohortPlace
import Splay.CohortPersistent

/-! A simultaneous trajectory of all the surviving members of a released
block, including inactive periods. Every retained member is certified to
have undergone neither an individual FAR event nor an intervening loss. -/
namespace DequeSplay.Cohort
open Forest

theorem roots_sorted {s : Forest} (order : s.Ordered) : s.roots.Pairwise (·<·) := by
  induction s with
  | nil => simp [roots]
  | cons x kids rest _ ih =>
    obtain ⟨low,sorted⟩ := List.pairwise_cons.mp order
    have tail := (List.pairwise_append.mp sorted).2.1
    exact List.pairwise_cons.mpr ⟨fun y m=>low y (List.mem_append_right _ (root_mem m)),ih tail⟩

theorem child_sorted {s K : Forest} {x : Nat} (o : s.Ordered) (h : s.Has x K) : K.Ordered := by
  induction s with
  | nil => simp at h
  | cons a A rest ih jh =>
    obtain ⟨oq,orr,_⟩ := List.pairwise_append.mp (List.pairwise_cons.mp o).2
    rcases has_cons.mp h with ⟨_,rfl⟩|m|m
    · exact oq
    · exact ih oq m
    · exact jh orr m

theorem Place.sorted {s xs} (loc : Place s xs) (o : s.Ordered) : xs.Pairwise (·<·) := by
  cases loc with
  | active pre post eq =>
    have h := roots_sorted o; rw [eq] at h
    exact (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.1
  | parked p K pre post has eq =>
    have h := roots_sorted (child_sorted o has); rw [eq] at h
    exact (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.1

theorem Motion.kept_clean {H : Trace} {t xs ys} (valid : t<H.n)
    (loc : Place (H.atTime t) xs) (step : Motion t (H.op t) (H.atTime t) xs ys)
    {z : Nat} (kept : z∈ys) : ¬(H.op t).Far z ∧ ∀p, ¬H.Capture t p z := by
  have sort := loc.sorted (H.ordered t (by omega))
  cases step with
  | quiet xs far sleep =>
    refine ⟨far z kept,?_⟩
    intro p link
    obtain ⟨op,_⟩ := H.capture_installs valid link
    exact sleep op z kept ((H.capture_path link).interior (H.ordered t (by omega))).2.1
  | steal ys y shift =>
    have lt := (List.pairwise_append.mp sort).2.2 z kept y (by simp)
    constructor
    · rw [shift]; simp [Op.Far,Nat.ne_of_gt lt]
    · intro p link
      have op := (H.capture_installs valid link).1
      rw [shift] at op; contradiction
  | round pre xs post pop path =>
    refine ⟨by rw [pop]; simp [Op.Far],?_⟩
    intro p link
    obtain ⟨_,edge⟩ := H.capture_installs valid link
    obtain ⟨K,own,below⟩ := edge_owner edge
    have real := H.step t valid
    rw [pop] at real
    obtain ⟨_,kids,rest,start,finish⟩ := real.next_pop
    have suffix : z∈keep false (H.atTime t).roots := by
      rw [path,keep_append,keep_append]; simp [kept]
    rw [start] at suffix
    have active : z∈(H.atTime (t+1)).roots := by
      change z∈keep true rest.roots at suffix
      rw [keep_real] at suffix
      rw [finish,roots_append]; exact List.mem_append_right _ suffix
    exact root_not_below (H.ordered _ (by omega)) own (root_mem below) active

/-- The local evolution is recorded against absolute unmodified row dates. -/
structure Follow (H : Trace) (start : Nat) (seed : List Nat) where
  members : Nat→List Nat
  initial : members start=seed
  placed : ∀t,start≤t → t≤H.n → Place (H.atTime t) (members t)
  next : ∀t,start≤t → t<H.n → Motion t (H.op t) (H.atTime t) (members t) (members (t+1))

private noncomputable def followState (H : Trace) (s : Nat) (xs : List Nat)
    (initial : Place (H.atTime s) xs) :
    (i : Nat) → {ys : List Nat // Place (H.atTime (s+i)) ys}
  | 0 => ⟨xs,initial⟩
  | i+1 => if valid : s+i<H.n then
      let old := followState H s xs initial i
      let witness := move (H.step (s+i) valid) (H.ordered (s+i) (by omega)) old.2
      ⟨Classical.choose witness,(Classical.choose_spec witness).1⟩
    else ⟨[],.active [] _ rfl⟩

noncomputable def follow (H : Trace) (s : Nat) (xs : List Nat) (initial : Place (H.atTime s) xs) :
    Follow H s xs where
  members t := (followState H s xs initial (t-s)).1
  initial := by change (followState H s xs initial (s-s)).1=xs; rw [Nat.sub_self]; rfl
  placed t lo _ := by simpa only [Nat.add_sub_of_le lo] using (followState H s xs initial (t-s)).2
  next t lo valid := by
    obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le lo
    subst t
    change Motion (s+d) (H.op (s+d)) (H.atTime (s+d))
      (followState H s xs initial ((s+d)-s)).1
      (followState H s xs initial ((s+d+1)-s)).1
    rw [show s+d-s=d by omega, show s+d+1-s=d+1 by omega]
    let old := followState H s xs initial d
    let w := move (H.step (s+d) valid) (H.ordered _ (by omega)) old.2
    have result := (Classical.choose_spec w).2
    simpa only [followState,valid,↓reduceDIte,old,w] using result

namespace Follow

theorem shrinks {H s xs} (F : Follow H s xs) {u v : Nat} (start : s≤u) (order : u≤v) (endT : v≤H.n) :
    (F.members v).Sublist (F.members u) :=
  interval_induction (P:=fun i=>(F.members i).Sublist (F.members u)) order (List.Sublist.refl _)
    (fun i ui iv old => (F.next i (by omega) (by omega)).subset.trans old)

theorem resident {H s xs} (F : Follow H s xs) {u v z : Nat} (start : s≤u) (_order : u≤v)
    (endT : v≤H.n) (now : z∈F.members v) :
    ∀t, u≤t → t<v → ¬(H.op t).Far z ∧ ∀p, ¬H.Capture t p z := by
  intro t past early
  have keep := (F.shrinks (show s≤t+1 by omega) (show t+1≤v by omega) endT).subset now
  exact (F.next t (by omega) (by omega)).kept_clean (by omega) (F.placed t (by omega) (by omega)) keep

end Follow
end DequeSplay.Cohort
