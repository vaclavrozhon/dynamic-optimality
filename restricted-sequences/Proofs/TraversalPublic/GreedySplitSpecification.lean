import TraversalPublic.GreedySpecification

/-! Independent geometric Greedy split specification. Each current component
has its ordered key list and a last-touch profile. A row uses the public
empty-closed-rectangle predicate on its OLD profile, stamps all selected
keys simultaneously, removes the source, and keeps both active intervals.
The input can stop at any time and can interleave arbitrary components. -/
namespace TraversalReview
namespace OrdinaryGreedySplit

structure Component where
  keys : List Int
  profile : Int → Int

def paint (s : Int) (keys : List Int) (h : Int → Int) (x y : Int) : Int :=
  if (Greedy.row keys h x).contains y then s else h y

inductive Run : Int → List Component → List Int → Nat → Prop where
  | stop (s : Int) (forest : List Component) : Run s forest [] 0
  | split {s : Int} {forest rest : List Component} {L R : List Int}
      {h : Int → Int} {x : Int} {word : List Int} {cost : Nat}
      (choose : forest.Perm (⟨L ++ x :: R, h⟩ :: rest))
      (next : Run (s + 1)
        (⟨L, paint s (L ++ x :: R) h x⟩ ::
         ⟨R, paint s (L ++ x :: R) h x⟩ :: rest) word cost) :
      Run s forest (x :: word) ((Greedy.row (L ++ x :: R) h x).length + cost)

def initial (P : BinaryTree Int) : Component :=
  ⟨P.toKeyList, fun y => (Greedy.height P : Int) - Greedy.depth P y⟩

end OrdinaryGreedySplit

def GreedySplitBound : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (P : BinaryTree Int), P.IsBST →
    ∀ (word : List Int) {cost : Nat},
      OrdinaryGreedySplit.Run ((Greedy.height P : Int) + 1)
        [OrdinaryGreedySplit.initial P] word cost →
      word.length ≤ cost ∧ cost ≤ C * P.num_nodes

end TraversalReview
