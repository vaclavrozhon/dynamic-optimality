import TraversalPublic.SplaySplitRecords

/-! A chronological Splay split forest has exactly the same rotation bill as
its recursive execution in parent-first order. Both true post-Splay children
are retained. Unfinished branches are represented by an empty request tree. -/
namespace TraversalReview.SplaySplit
open BinaryTree SplayTree SplayOrdinary

abbrev Tree := BinaryTree Nat

/-- Literal recursive split cost. Empty request trees allow any run prefix. -/
inductive TreeBill : Tree → Tree → Nat → Nat → Prop where
  | stop (t : Tree) : TreeBill t .nil 0 0
  | cut {t l r L R : Tree} {x m₁ m₂ a₁ a₂ : Nat}
      (present : x ∈ t) (result : splay t x = .node x l r)
      (left : TreeBill l L m₁ a₁) (right : TreeBill r R m₂ a₂) :
      TreeBill t (.node x L R) (1 + m₁ + m₂) ((descend t x).2.length + a₁ + a₂)

/-- The independent continuation bill of a forest of genuine components. -/
private inductive Plans : List Component → Nat → Nat → Prop where
  | nil : Plans [] 0 0
  | cons {c : Component} {q : Tree} {cs : List Component} {m₁ m₂ a₁ a₂ : Nat}
      (head : TreeBill c.1 q m₁ a₁) (tail : Plans cs m₂ a₂) :
      Plans (c :: cs) (m₁ + m₂) (a₁ + a₂)

private theorem Plans.reorder {f g : List Component} (rearrange : f.Perm g) :
    ∀ {m a}, Plans f m a → Plans g m a := by
  induction rearrange with
  | nil => exact fun p => p
  | cons c _ ih =>
    intro m a p
    cases p with
    | cons h t => exact .cons h (ih t)
  | swap x y f =>
    intro m a p
    cases p with
    | cons u t =>
      cases t with
      | cons v w => simpa [Nat.add_left_comm, Nat.add_assoc] using
          (Plans.cons v (Plans.cons u w))
  | trans _ _ h j => exact fun p => j (h p)

private theorem stopped (f : List Component) : Plans f 0 0 := by
  induction f with
  | nil => exact .nil
  | cons c _ ih => exact .cons (.stop c.1) ih

private theorem Run.plans {t f m a z} (run : Run t f m a z) : Plans f m a := by
  induction run with
  | stop t f => exact stopped f
  | split t x T l r h f rest m a z choose present result next ih =>
    apply Plans.reorder choose.symm
    cases ih with
    | cons left remaining =>
      cases remaining with
      | cons right unchanged =>
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Plans.cons (c := (T,h)) (.cut present result left right) unchanged)

/-- Any interleaving of any number of genuine splits yields a single
reference tree with the same request count and exact rotation count. -/
theorem Run.canonical {T : Tree} {h : SplayTraversal.Physical.Date.Height} {t m a z : Nat}
    (run : Run t [(T,h)] m a z) : ∃ Q, TreeBill T Q m a := by
  cases run.plans with
  | cons head tail =>
    cases tail
    simp only [Nat.add_zero]
    exact ⟨_, head⟩

theorem TreeBill.pivots {T Q : Tree} {m a : Nat} (h : TreeBill T Q m a) :
    Q.toKeyList.length = m := by
  induction h with
  | stop => rfl
  | cut _ _ _ _ l r => simp [toKeyList, l, r]; omega

end TraversalReview.SplaySplit
#print axioms TraversalReview.SplaySplit.Run.canonical
