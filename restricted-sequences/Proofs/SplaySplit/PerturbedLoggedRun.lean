import SplaySplit.PerturbedForestFlags
import SplaySplit.PerturbedTrackRun

/-! Keep the actual row states of the chronological split forest.
The inherited operational losing counter equals the explicit global
consecutive-contact site count on this very same physical log. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section

inductive LoggedRun : Nat → List TrackedComponent → List Row → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | stop (t : Nat) (F : List TrackedComponent) : LoggedRun t F [] 0 0 0 0 0 0
  | split (t x : Nat) (c : TrackedComponent) (p : Packing Nat) (l r : BinaryTree Nat) (F rest : List TrackedComponent)
      (rows : List Row) (m rotations records extra losses first : Nat) (positive : 0 < t)
      (fresh : Date.Cold c.clock (t : Int) c.tree) (present : x ∈ c.tree)
      (path : p.frames = (descend c.tree x).2)
      (result : p.finish c.tree x = .node x l r) (choose : F.Perm (c :: rest))
      (next : LoggedRun (t + 1)
        (c.cut false x t p l r positive fresh present path result ::
         c.cut true x t p l r positive fresh present path result :: rest)
        rows m rotations records extra losses first) :
      LoggedRun t F (⟨c.tree, x, p⟩ :: rows) (m + 1) (p.frames.length + rotations)
        ((Date.marks c.clock c.tree x).card + records) (p.extra + extra) ((c.lossHits x).card + losses)
        ((firstHits c.tree c.clock x).card + first)

theorem TrackedRun.record {t F m a z R L first} (run : TrackedRun t F m a z R L first) :
    ∃ rows, LoggedRun t F rows m a z R L first := by
  induction run with
  | stop t F => exact ⟨[], .stop t F⟩
  | split t x c p l r F rest m a z R L first positive fresh present path result choose next ih =>
    obtain ⟨rows, recorded⟩ := ih
    exact ⟨_, .split t x c p l r F rest rows m a z R L first positive fresh present path result choose recorded⟩

namespace LoggedRun

theorem erase {t F rows m a z R L first} (run : LoggedRun t F rows m a z R L first) :
    TrackedRun t F m a z R L first := by
  induction run with
  | stop t F => exact .stop t F
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    exact .split t x c p l r F rest m a z R L first positive fresh present path result choose ih

theorem length {t F rows m a z R L first} (run : LoggedRun t F rows m a z R L first) : rows.length = m := by
  induction run with
  | stop => rfl
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    simpa using congrArg Nat.succ ih

theorem loss_counter {t F rows m a z R L first} (run : LoggedRun t F rows m a z R L first) :
    ∀ flag : Nat → Bool, Separated F → FlagsAgree F flag → L = ContactLog.counter flag rows := by
  induction run with
  | stop => exact fun _ _ _ => rfl
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    intro flag separate agree
    have apartNext := separated_step separate choose x t p l r positive fresh present path result
    have agreeNext := flags_agree_step separate agree choose x t p l r positive fresh present path result
    have later := ih (paintFlag flag p c.tree x) apartNext agreeNext
    have cm : c ∈ F := choose.mem_iff.2 List.mem_cons_self
    have row : c.lossHits x = lossVisits c.tree flag x :=
      lossVisits_congr x (agree c cm)
    exact congrArg₂ Nat.add (congrArg Finset.card row) later

theorem visits {t F rows m a z R L first} (run : LoggedRun t F rows m a z R L first) :
    (rows.map (fun r => r.hits.card)).sum = a + m := by
  induction run with
  | stop => rfl
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    have unique : (visited c.tree x).toFinset.card = (visited c.tree x).length :=
      List.toFinset_card_of_nodup (visited_nodup _ c.bst)
    have size := congrArg List.length (visited_native c.bst present)
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_singleton] at size
    rw [←path] at size
    simp only [Row.hits] at ih
    simp only [List.map_cons, List.sum_cons, Row.hits]
    omega

theorem physical {t F rows m a z R L first} (run : LoggedRun t F rows m a z R L first) :
    ∀ r ∈ rows, r.tree.IsBST ∧ r.source ∈ r.tree := by
  induction run with
  | stop => simp
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    intro row member
    rcases List.mem_cons.1 member with here | later
    · subst row
      exact ⟨c.bst, present⟩
    · exact ih row later


theorem extra_sum {t F rows m a z R L first} (run : LoggedRun t F rows m a z R L first) :
    (rows.map (fun r => r.packing.extra)).sum = R := by
  induction run with
  | stop => rfl
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    simpa using congrArg (p.extra + ·) ih

theorem physical_path {t F rows m a z R L first} (run : LoggedRun t F rows m a z R L first) :
    ∀ row ∈ rows, row.packing.frames = (descend row.tree row.source).2 := by
  induction run with
  | stop => simp
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    intro row member
    rcases List.mem_cons.mp member with here | later
    · subst row; exact path
    · exact ih row later

end LoggedRun

/-- A global receipt count, on an actual chronological physical row log,
controls the native split cost for every component interleaving. -/
theorem actual_volume_by_receipts (P : BinaryTree Nat) (bst : P.IsBST) {m a z R : Nat}
    (native : Run 1 [(P, Date.initial P)] m a z R) :
    ∃ rows L first, LoggedRun 1 [TrackedComponent.root P bst] rows m a z R L first ∧ rows.length = m ∧
      L = (ContactLog.sites rows.get).card ∧
      a + m ≤ 42 * P.num_nodes + 8 * (ContactLog.sites rows.get).card + R := by
  obtain ⟨L, first, run, bound⟩ := actual_volume P bst native
  obtain ⟨rows, recorded⟩ := run.record
  have separate : Separated [TrackedComponent.root P bst] := by simp [Separated]
  have agree : FlagsAgree [TrackedComponent.root P bst] (fun _ => false) := by
    intro c member y _
    obtain rfl := List.mem_singleton.1 member
    rfl
  have counter := recorded.loss_counter (fun _ => false) separate agree
  have sites : L = (ContactLog.sites rows.get).card := counter.trans (ContactLog.counter_sites rows)
  exact ⟨rows, L, first, recorded, recorded.length, sites, by simpa only [sites] using bound⟩

end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.LoggedRun.loss_counter
#print axioms SplaySplit.Perturbed.actual_volume_by_receipts

#print axioms SplaySplit.Perturbed.LoggedRun.extra_sum
