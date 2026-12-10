import SplaySplit.PerturbedCalendarRectangle
import SplaySplit.PerturbedPieceBracket

/-! Native physical brackets for parent tables on the actual split log.
The hypotheses describe only the static query-piece geometry and the
order of true donors; the Splay winning visit is proved, not postulated. -/
namespace SplaySplit.Perturbed.Calendar
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained
noncomputable section

structure Physical {T : Tree} (plan : CompletePlan T) (P : Calendar plan.rows.get) : Prop where
  entry : ∀ {u}, u ∈ P.roots → P.cut u < plan.rows.length
  ambient : ∀ {u y} (root : u ∈ P.roots), y ∈ P.inside u →
    y ∈ (plan.rows.get ⟨P.cut u, entry root⟩).tree
  order : ∀ {u v a b}, u ∈ P.roots → v ∈ P.roots → P.level u = P.level v →
    u < v → a ∈ P.inside u → b ∈ P.inside v → a < b
  piece : ∀ {a}, a ∈ P.roots → ∃ A U : Tree, WholeSubtree A plan.queryTree ∧
    Top U A ∧ ∀ i : Fin plan.rows.length, P.owner i = a ↔ (plan.rows.get i).source ∈ U
  before_donor : ∀ {a b u v}, u ∈ P.roots → v ∈ P.roots → P.parent u = P.parent v →
    P.cut a < P.cut b → ∀ (w : P.Crossing a u) (z : P.Crossing b v), w.donor < z.donor

theorem Physical.bracket {T : Tree} (plan : CompletePlan T) (bst : T.IsBST)
    {P : Calendar plan.rows.get} (phy : Physical plan P) (nest : P.Nested) (j : Nat) :
    P.Bracket j := by
  intro l r b lr lD rD lb lc cr
  have lmem := l.root_mem
  have rmem := r.root_mem
  have bmem := b.root_mem
  let wl := P.witness l
  let wr := P.witness r
  let wb := P.witness b
  let D := P.parent b.val.2
  have rootD : D ∈ P.roots := nest.parent_mem bmem.2.1
  have earlierL := phy.before_donor lmem.2.1 bmem.2.1 lD lb wl wb
  have earlierR := phy.before_donor rmem.2.1 bmem.2.1 rD (lr ▸ lb) wr wb
  have left := phy.order lmem.2.1 bmem.2.1 (lmem.2.2.trans bmem.2.2.symm) lc wl.member wb.member
  have right := phy.order bmem.2.1 rmem.2.1 (bmem.2.2.trans rmem.2.2.symm) cr wb.member wr.member
  have lm := nest.includes lmem.2.1 wl.member
  have rm := nest.includes rmem.2.1 wr.member
  rw [lD] at lm
  rw [rD] at rm
  have extL := phy.ambient rootD lm
  have extR := phy.ambient rootD rm
  obtain ⟨A, U, ambient, part, inpiece⟩ := phy.piece lmem.1
  let e : Fin plan.rows.length := ⟨P.cut D, phy.entry rootD⟩
  have mL := (inpiece wl.donor).1 wl.issuer
  have mR := (inpiece wr.donor).1 (wr.issuer.trans lr.symm)
  obtain ⟨g, _, _, gU, hit, _⟩ := plan.bracket_in_piece bst ambient part (entry := e)
    left right mL mR wl.next.first wr.next.first (max_lt earlierL earlierR) wb.before
      wb.next.first extL extR
  exact ⟨g, (inpiece g).2 gU, hit⟩

end
end SplaySplit.Perturbed.Calendar
#print axioms SplaySplit.Perturbed.Calendar.Physical.bracket
