import SplayLaminar.MixedCenterGeometry
import SplayLaminar.MixedHistory
import SplayLaminar.GeometricCost

/-! An actual boundary receipt consumes its distinct previously requested mate.
This row count uses the physical mixed sequence and its retained piece dates. -/
namespace SplayLaminar.Mixed.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H:SplayLaminar.Mixed.Execution)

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

theorem full_receivers (i:Fin H.dates) :
    (Gap.receiverSet H.initial H.word i).card≤
      ((H.frames i.val).filter (fun x=>decide (H.old i.val x))).length := by
  have real:=H.native_bst i.isLt
  have own:=H.native_has i.isLt
  unfold Gap.receiverSet frames
  rw [H.state_agrees i]
  refine (List.toFinset_card_le _).trans (cross_old _ _ _ ?_)
  intro frame fm off
  apply decide_eq_true
  by_contra new
  have m:frame.key∈(H.atDate i.val).hits:=by
    rw [show (H.atDate i.val).hits=(H.frames i.val).reverse++[(H.row i.val).key] from visited_native real own]
    apply List.mem_append_left
    apply List.mem_reverse.2
    unfold frames
    rw [H.state_agrees i]
    exact List.mem_map_of_mem fm
  have ic:=H.subtree_in_component i ((H.fresh_iff i.isLt m).1 new)
  simp [ic] at off

theorem full_receivers_sum : (∑i:Fin H.dates,(Gap.receiverSet H.initial H.word i).card)≤19*H.dates := by
  have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>H.full_receivers i)
  have eq: (∑i:Fin H.dates,((H.frames i.val).filter (fun x=>decide (H.old i.val x))).length)=H.historical H.allRows:=by
    unfold historical allRows
    exact Fin.sum_univ_eq_sum_range (fun t=>((H.frames t).filter (fun x=>decide (H.old t x))).length) H.dates
  exact (r.trans_eq eq).trans H.historical_nineteen

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.full_receivers_sum
