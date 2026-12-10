import SplayLaminar.LossProjectedRectangle
import SplayLaminar.LossPieceBracket
import SplayLaminar.LossLiftBudget

/-! The projected table is bounded by physical Splay visits on every
connected level partition with the stated elementary input-tree facts. -/
namespace SplayLaminar.Preorder.Execution.LossLayout
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {H : Execution} (P : LossLayout H)

/-- Input geometries used solely to locate the bracket in a real ancestor piece. -/
structure Physical : Prop where
  entry : ∀ {u}, u∈P.roots → P.cut u < H.dates
  ambient : ∀ {u y}, u∈P.roots → y∈P.inside u → y∈(H.row (P.cut u)).tree
  order : ∀ {u v a b}, u∈P.roots → v∈P.roots → P.level u=P.level v →
    u<v → a∈P.inside u → b∈P.inside v → a<b
  piece : ∀ {a}, a∈P.roots → ∃T U:BinaryTree Nat, WholeSubtree T H.input ∧
    Retained.Top U T ∧ ∀i : Fin H.dates,P.owner i=a ↔ H.word i∈U
  before_donor : ∀ {a b u v}, u∈P.roots → v∈P.roots →
    P.parent u=P.parent v → P.cut a<P.cut b →
    ∀(w:P.Crossing a u)(x:P.Crossing b v),w.donor<x.donor

variable {P}
theorem Physical.bracket (phy:P.Physical) (nest:P.Nested) (j:Nat) : P.Bracket j := by
  intro l r b lr lD rD lb lc cr
  have lmem := l.root_mem
  have rmem := r.root_mem
  have bmem := b.root_mem
  let wl := P.witness l
  let wr := P.witness r
  let wb := P.witness b
  let D := P.parent b.val.2
  have rootD : D∈P.roots := nest.parent_mem bmem.2.1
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
  obtain ⟨T,U,ambient,part,inpiece⟩ := phy.piece lmem.1
  let e : Fin H.dates := ⟨P.cut D,phy.entry rootD⟩
  have mL := (inpiece wl.donor).mp wl.issuer
  have mR := (inpiece wr.donor).mp (wr.issuer.trans lr.symm)
  obtain ⟨g,_,_,gU,won⟩ := H.bracket_in_piece ambient part (entry:=e) mL mR
    (max_lt earlierL earlierR) wb.before wl.next.first wr.next.first wb.next.first extL extR left right
  exact ⟨g,(inpiece g).mpr gU,won.1⟩

theorem sites_volume (H:Execution) : H.sites.card ≤ H.rowCost (range H.dates) := by
  apply Finset.card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (List.toFinset_card_le _)

theorem higher_sum {levels:Nat} (bound:∀u∈P.roots,P.level u<levels) (j:Nat) :
    (P.higher j).card ≤ ∑l∈Ico (j+1) levels,(P.marks l).card := by
  apply card_biUnion_le.trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro l lm
  obtain ⟨lmem,lt⟩ := mem_filter.mp lm
  obtain ⟨u,um,rfl⟩ := mem_image.mp lmem
  exact mem_Ico.mpr ⟨lt,bound u um⟩

/-- Native total of the physical universal tables, with the win bill
charged only on the true row volume. -/
theorem marks_budget (co:P.Coordinates) (nest:P.Nested) (phy:P.Physical)
    (levels population k:Nat) (positive:0<k) (bound:∀u∈P.roots,P.level u<levels)
    (density:∀j<levels,1024^j*(P.roots.filter (fun u=>P.level u=j)).card ≤ population) :
    k*(∑j∈range levels,(P.marks j).card) ≤
      2*k*(1+2*k)*population+4*H.rowCost (range H.dates) := by
  let T := H.rowCost (range H.dates)
  have g := SplayLossLift.parent_budget levels population (2*T) k 2
    (fun j=>(P.marks j).card) (fun j=>(P.roots.filter (fun u=>P.level u=j)).card) density
  suffices b : k*(∑j∈range levels,(P.marks j).card) ≤ 2*k*(1+2*k)*population+2*(2*T) by
    simpa only [Nat.mul_assoc,show 4*T=2*(2*T) by omega,T] using b
  apply g
  intro j _
  let q := k*16^j
  have step := P.level_recurrence co nest j (phy.bracket nest j) q (Nat.mul_pos positive (by positivity))
  calc
    q*(P.marks j).card ≤ 4*q*(P.higher j).card+
      (2*q*q+q)*(P.roots.filter (fun u=>P.level u=j)).card+2*H.sites.card := step
    _ ≤ 4*q*(∑l∈Ico (j+1) levels,(P.marks l).card)+
      (2*q*q+q)*(P.roots.filter (fun u=>P.level u=j)).card+2*T := by
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (higher_sum bound j)) _)
        (Nat.mul_le_mul_left _ (sites_volume H))
    _ = _ := by dsimp [q]; ring

end
end SplayLaminar.Preorder.Execution.LossLayout
