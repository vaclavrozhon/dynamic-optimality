import SplaySplit.PerturbedCompletePlan

/-! Every chronological forest prefix has a full recursive representative
with exactly its actual rotations and extra singles. Unfinished components
are completed by deleting their present roots using the empty plan. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical

private inductive Plans : List Component → Nat → Nat → Prop where
  | nil : Plans [] 0 0
  | cons {c : Component} {cs : List Component} {a R : Nat}
      (head : CompletePlan c.1) (tail : Plans cs a R) :
      Plans (c :: cs) (head.rotations + a) (head.extra + R)

private theorem Plans.reorder {F G : List Component} (perm : F.Perm G) :
    ∀ {a R}, Plans F a R → Plans G a R := by
  induction perm with
  | nil => exact fun p => p
  | cons c _ ih =>
    intro a R p
    cases p with
    | cons head tail => exact .cons head (ih tail)
  | swap x y F =>
    intro a R p
    cases p with
    | cons first tail =>
      cases tail with
      | cons second rest =>
        simpa [Nat.add_left_comm,Nat.add_assoc] using
          (Plans.cons second (Plans.cons first rest))
  | trans _ _ first second => exact fun p => second (first p)

private theorem stopped (F : List Component) : Plans F 0 0 := by
  induction F with
  | nil => exact .nil
  | cons c cs ih =>
    simpa only [CompletePlan.roots_rotations,CompletePlan.roots_extra,Nat.zero_add] using
      Plans.cons (CompletePlan.roots c.1) ih

private theorem Run.plans {t F m a z R} (run : Run t F m a z R) : Plans F a R := by
  induction run with
  | stop t F => exact stopped F
  | split t x T l r h p F rest m a z R choose present path result next ih =>
    apply Plans.reorder choose.symm
    cases ih with
    | cons left remaining =>
      cases remaining with
      | cons right unchanged =>
        simpa [CompletePlan.rotations,CompletePlan.extra,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
          (Plans.cons (c := (T,h))
            (.cut x l r present ⟨p,path,result⟩ left right) unchanged)

theorem Run.complete_actual {T : Tree} {h : Date.Height} {t m a z R : Nat}
    (run : Run t [(T,h)] m a z R) :
    ∃ plan : CompletePlan T, plan.rotations = a ∧ plan.extra = R := by
  cases run.plans with
  | cons head tail =>
    cases tail
    simp only [Nat.add_zero]
    exact ⟨head,rfl,rfl⟩

theorem Run.requests_le {t F m a z R} (run : Run t F m a z R) :
    m ≤ (F.map (fun c => c.1.num_nodes)).sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | split t x T l r h p F rest m a z R choose present path result next ih =>
    rw [(choose.map (fun c => c.1.num_nodes)).sum_eq]
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    have sizes := congrArg List.length (p.finish_keys path)
    rw [result] at sizes
    simp only [toKeyList,List.length_cons,List.length_append,List.length_nil,
      ←num_nodes_eq_length_toKeyList] at sizes
    omega

/-- The full representative dominates visits, and preserves the original
extra budget exactly. It introduces only zero-rotation root deletions. -/
theorem Run.complete_volume {T : Tree} {h : Date.Height} {t m a z R : Nat}
    (run : Run t [(T,h)] m a z R) (bst : T.IsBST) :
    ∃ plan : CompletePlan T, plan.rotations = a ∧ plan.extra = R ∧
      a + m ≤ (plan.rows.map (fun row => row.hits.card)).sum := by
  obtain ⟨plan,rotations,extra⟩ := run.complete_actual
  have count := run.requests_le
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at count
  refine ⟨plan,rotations,extra,?_⟩
  rw [plan.visits bst,rotations]
  omega

end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.Run.complete_actual
#print axioms SplaySplit.Perturbed.Run.complete_volume
