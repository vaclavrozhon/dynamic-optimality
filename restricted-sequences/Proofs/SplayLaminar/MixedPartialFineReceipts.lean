import SplayLaminar.MixedPartialExecution
import SplayLaminar.MixedCenterPayments

/-! A paired receipt from the source's old gap has a distinct mate outside
the input subtree's rank hull, including when the dictionary has additional
unrequested names. -/
namespace SplayLaminar.Mixed.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem cross_old (fs : List (Frame Nat)) (live old : Nat→Bool)
    (outside : ∀a∈fs,live a.key=false → old a.key=true) :
    (Gap.crossingNames live fs).length≤((fs.map Frame.key).filter old).length := by
  induction fs using List.twoStepInduction with
  | nil => simp [Gap.crossingNames]
  | singleton => simp [Gap.crossingNames]
  | cons_cons a b fs ih=>
    have tail:=ih (fun f fm=>outside f (by simp [fm]))
    have oa:=outside a (by simp)
    have ob:=outside b (by simp)
    cases ha:live a.key <;> cases hb:live b.key <;>
      cases aa:old a.key <;> cases bb:old b.key <;>
      simp_all [Gap.crossingNames] <;> omega

theorem physical_receivers (E:SplayLaminar.Mixed.PartialExecution) (i:Fin E.dates) :
    (Gap.receiverSet E.initial E.word i).card ≤
      ((E.truePath i).toFinset.filter (fun y=>y<E.skeleton.lo i ∨ E.skeleton.hi i<y)).card := by
  let far:=fun y:Nat=>decide (y<E.skeleton.lo i ∨ E.skeleton.hi i<y)
  let fs:=(descend (E.queryState i) (E.word i)).2
  have native:E.truePath i=(fs.map Frame.key).reverse++[E.word i]:=
    visited_native (seq_bst E.initialBST E.word i.castSucc)
      (seq_member (E.present i) E.word i.castSucc)
  have eq:((E.truePath i).toFinset.filter (fun y=>y<E.skeleton.lo i ∨ E.skeleton.hi i<y))=
        ((E.truePath i).filter far).toFinset:=by ext y;simp [far]
  have sparse:((fs.map Frame.key).filter far).length≤((E.truePath i).filter far).length:=by
    rw [native]
    simp only [List.filter_append,List.length_append,List.filter_reverse,List.length_reverse]
    omega
  unfold Gap.receiverSet
  rw [eq,List.toFinset_card_of_nodup ((visited_nodup _ (seq_bst E.initialBST E.word i.castSucc)).filter _)]
  apply (List.toFinset_card_le _).trans
  apply le_trans _ sparse
  exact cross_old _ _ _ (by
    intro f _ off
    apply decide_eq_true
    by_contra! within
    have active:E.Active i f.key:=by constructor <;> omega
    simp [E.active_component active] at off)

theorem physical_receivers_sum (E:SplayLaminar.Mixed.PartialExecution) :
    (∑i:Fin E.dates,(Gap.receiverSet E.initial E.word i).card) ≤ 15*E.dates+4*E.footprint.card :=
  (sum_le_sum (fun i _=>E.physical_receivers i)).trans E.exterior_count

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.physical_receivers_sum
