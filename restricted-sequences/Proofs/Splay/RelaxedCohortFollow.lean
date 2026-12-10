import Splay.RelaxedCohortPlace
import Splay.RelaxedReceipts

/-! A simultaneous trajectory of all the surviving members of a released
block, including inactive periods. Every retained member is certified to
have undergone neither an individual FAR event nor an intervening loss. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open Forest

theorem Motion.kept_clean {H : Trace κ} {t xs ys} (valid : t<H.n)
    (loc : Place (H.atTime t) xs) (step : Motion κ t (H.op t) (H.atTime t) (H.atTime (t+1)) (H.pairs t) xs ys)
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
  | round pre xs post ys pop path sub bal active erased =>
    refine ⟨by rw [pop]; simp [Op.Far],?_⟩
    intro p link
    obtain ⟨_,edge⟩:=H.capture_installs valid link
    obtain ⟨K,own,below⟩:=edge_owner edge
    exact root_not_below (H.ordered _ (by omega)) own (root_mem below) (active z kept)

theorem Motion.kept_of_clean {H : Trace κ} {t xs ys} (valid : t<H.n)
    (step : Motion κ t (H.op t) (H.atTime t) (H.atTime (t+1)) (H.pairs t) xs ys)
    {z : Nat} (member : z∈xs) (alive : t<z) (far : ¬(H.op t).Far z)
    (uncut : ∀p,¬H.Capture t p z) : z∈ys := by
  cases step with
  | quiet xs => exact member
  | steal ys y op => rcases List.mem_append.mp member with kept|last
                     · exact kept
                     · simp only [List.mem_singleton] at last
                       subst z
                       exact (far (.inl op)).elim
  | round pre xs post ys pop path sub bal active erased =>
    by_contra no
    rcases erased z member no with eq|⟨p,loss⟩
    · omega
    · exact uncut p loss

/-- The local evolution is recorded against absolute unmodified row dates. -/
structure Follow (H : Trace κ) (start : Nat) (seed : List Nat) where
  members : Nat→List Nat
  initial : members start=seed
  placed : ∀t,start≤t → t≤H.n → Place (H.atTime t) (members t)
  next : ∀t,start≤t → t<H.n → Motion κ t (H.op t) (H.atTime t) (H.atTime (t+1)) (H.pairs t) (members t) (members (t+1))

private noncomputable def followState (H : Trace κ) (s : Nat) (xs : List Nat)
    (initial : Place (H.atTime s) xs) :
    (i : Nat) → {ys : List Nat // Place (H.atTime (s+i)) ys}
  | 0 => ⟨xs,initial⟩
  | i+1 => if valid : s+i<H.n then
      let old := followState H s xs initial i
      let witness := move (H.step (s+i) valid) (H.ordered (s+i) (by omega)) old.2
      ⟨Classical.choose witness,(Classical.choose_spec witness).1⟩
    else ⟨[],.active [] _ rfl⟩

noncomputable def follow (H : Trace κ) (s : Nat) (xs : List Nat) (initial : Place (H.atTime s) xs) :
    Follow H s xs where
  members t := (followState H s xs initial (t-s)).1
  initial := by change (followState H s xs initial (s-s)).1=xs; rw [Nat.sub_self]; rfl
  placed t lo _ := by simpa only [Nat.add_sub_of_le lo] using (followState H s xs initial (t-s)).2
  next t lo valid := by
    obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le lo
    subst t
    change Motion κ (s+d) (H.op (s+d)) (H.atTime (s+d)) (H.atTime (s+d+1)) (H.pairs (s+d))
      (followState H s xs initial ((s+d)-s)).1
      (followState H s xs initial ((s+d+1)-s)).1
    rw [show s+d-s=d by omega, show s+d+1-s=d+1 by omega]
    let old := followState H s xs initial d
    let w := move (H.step (s+d) valid) (H.ordered _ (by omega)) old.2
    have result := (Classical.choose_spec w).2
    simpa only [followState,valid,↓reduceDIte,old,w] using result

namespace Follow

theorem shrinks {H : Trace κ} {s xs} (F : Follow H s xs) {u v : Nat} (start : s≤u) (order : u≤v) (endT : v≤H.n) :
    (F.members v).Sublist (F.members u) :=
  interval_induction (P:=fun i=>(F.members i).Sublist (F.members u)) order (List.Sublist.refl _)
    (fun i ui iv old => (F.next i (by omega) (by omega)).subset.trans old)

theorem resident {H : Trace κ} {s xs} (F : Follow H s xs) {u v z : Nat} (start : s≤u) (_order : u≤v)
    (endT : v≤H.n) (now : z∈F.members v) :
    ∀t, u≤t → t<v → ¬(H.op t).Far z ∧ ∀p, ¬H.Capture t p z := by
  intro t past early
  have keep := (F.shrinks (show s≤t+1 by omega) (show t+1≤v by omega) endT).subset now
  exact (F.next t (by omega) (by omega)).kept_clean (by omega) (F.placed t (by omega) (by omega)) keep

end Follow
end DequeSplay.Relaxed.Cohort
