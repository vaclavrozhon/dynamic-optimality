import SplayLaminar.MixedExecution
import SplayTraversal.MixedChild
import SplayTraversal.MixedExteriorBudget

/-! Literal old-frame and exterior-key budgets for any realization of the
oriented DFS interval calendar, on the original ordinary Splay updates. -/
namespace SplayLaminar.Mixed.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H : Execution)

private theorem physical_path (i : Fin H.dates) :
    SplayTraversal.Physical.Mixed.path H.initial H.word i = (H.atDate i.val).hits := by
  change visited (splaySeq H.initial H.word i.castSucc) (H.word i) = _
  rw [←H.state_agrees i]
  rfl

theorem touched_population : (SplayTraversal.Physical.Mixed.names H.initial H.word).card ≤ H.dates := by
  have sub : SplayTraversal.Physical.Mixed.names H.initial H.word ⊆ (univ : Finset (Fin H.dates)).image H.word := by
    intro y ym
    obtain ⟨i,_,seen⟩ := mem_biUnion.mp ym
    have direct := List.mem_toFinset.1 seen
    rw [H.physical_path] at direct
    obtain ⟨j,valid,key⟩ := H.query_date (H.on_input i.isLt direct)
    exact mem_image.mpr ⟨⟨j,valid⟩,mem_univ _,key⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem historical_from_calendar (C : SplayTraversal.Physical.Mixed.Calendar H.initial H.word)
    (exterior : ∀i : Fin H.dates, ∀y∈(H.atDate i.val).hits,
      H.old i.val y → y < C.lo i ∨ C.hi i < y) :
    H.historical H.allRows ≤ 19*H.dates := by
  have has (i : Fin H.dates) : H.word i ∈ H.initial :=
    (H.same _).2 (SplayLaminar.Preorder.request_in (H.row_mem i.isLt))
  have physical := SplayTraversal.Physical.Mixed.exterior_budget C H.initialBST has
    (fun i j d child => SplayTraversal.Physical.Mixed.nonempty_child H.initial H.word H.initialBST has C child)
  have row (i : Fin H.dates) :
      ((H.frames i.val).filter (fun y=>decide (H.old i.val y))).length ≤
      (SplayTraversal.Physical.Mixed.exteriorVisits C i).card := by
    let F:=H.frames i.val
    have shape : (H.atDate i.val).hits = F.reverse ++ [(H.row i.val).key] :=
      visited_native (H.native_bst i.isLt) (H.native_has i.isLt)
    have nd : (H.atDate i.val).hits.Nodup := visited_nodup _ (H.native_bst i.isLt)
    rw [shape,List.nodup_append] at nd
    have fd : F.Nodup := List.nodup_reverse.mp nd.1
    rw [←List.toFinset_card_of_nodup (fd.filter (fun y=>decide (H.old i.val y)))]
    apply card_le_card
    intro y ym
    obtain ⟨frame,old⟩ := List.mem_filter.1 (List.mem_toFinset.1 ym)
    have hit : y∈(H.atDate i.val).hits := shape ▸ List.mem_append_left _ (List.mem_reverse.2 frame)
    exact mem_filter.mpr ⟨List.mem_toFinset.2 (H.physical_path i ▸ hit),exterior i y hit (of_decide_eq_true old)⟩
  have all := sum_le_sum (s:=univ) (fun i _=>row i)
  rw [Fin.sum_univ_eq_sum_range (fun t=>((H.frames t).filter (fun y=>decide (H.old t y))).length)] at all
  have size := H.touched_population
  change (∑t∈range H.dates,((H.frames t).filter (fun y=>decide (H.old t y))).length) ≤ _
  omega

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.historical_from_calendar
