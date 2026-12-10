module

public import Solution.EmptyingMod1

/-! The assignment-level duality used inside MWYZ's
`EmptyingSimInternal.mirror_eject_to_oneSided`, exposed before the
choice of a one-sided executor so that a genuinely compiled witness
can be passed through the same dual. The order reversal and the
offline-assignment structure proof follow pinned revision 2b2f071. -/
@[expose] public section
namespace DequeSplay.PinnedDual
open SplayTree Solution.EmptyingMod1.EmptyingSimInternal

theorem assignment {α : Type} [LinearOrder α] {m : ℕ}
    (init : BST α) (ops : Fin m → DequeOp α) (asn : ThreeWayKeyAssignment init ops)
    (hValid : ValidDequeSeq init.tree ops) :
    ∃ (initDual : BST αᵒᵈ) (opsDual : Fin m → DequeOp αᵒᵈ)
      (asnDual : ThreeWayKeyAssignment initDual opsDual),
      ValidDequeSeq initDual.tree opsDual ∧ popCount opsDual=ejectCount ops ∧
        asnDual.cPopU=asn.cEjectW := by
  have hantiD : ∀ x y : α, OrderDual.toDual x < OrderDual.toDual y ↔ y < x :=
    fun _ _ => Iff.rfl
  have hantiR : ∀ x y : ℝ, -x < -y ↔ y < x :=
    fun _ _ => neg_lt_neg_iff
  let initDual : BST αᵒᵈ := {
    tree := flipTree OrderDual.toDual init.tree
    hBST := isBST_flipTree hantiD init.hBST
  }
  let opsDual : Fin m → DequeOp αᵒᵈ := fun i => flipOp OrderDual.toDual (ops i)
  let T0Dual : BinaryTree ℝ := flipTree (fun x => -x) asn.T0
  let opsRDual : Fin m → DequeOp ℝ := fun i => flipOp (fun x => -x) (asn.opsR i)
  have hValidDual : ValidDequeSeq initDual.tree opsDual :=
    (validDequeSeq_flipTree hantiD init.tree ops).mpr hValid
  have hpCountDual : popCount opsDual = ejectCount ops :=
    popCount_flipOp OrderDual.toDual ops
  have heCountDual : ejectCount opsDual = popCount ops :=
    ejectCount_flipOp OrderDual.toDual ops
  let asnDual : ThreeWayKeyAssignment initDual opsDual := {
    T0 := T0Dual
    opsR := opsRDual
    Lm := -asn.Rm
    Rm := -asn.Lm
    hLmRm := neg_lt_neg asn.hLmRm
    hKind := fun i => by
      have hk := asn.hKind i
      cases h1 : ops i <;> cases h2 : asn.opsR i <;>
        · rw [h1, h2] at hk
          simp [opsDual, opsRDual, h1, h2, flipOp, DequeOp.sameKind] at hk ⊢
    hValidR := (validDequeSeq_flipTree hantiR asn.T0 asn.opsR).mpr asn.hValidR
    hBST := fun t => by
      rw [dequeSeq_flipTree hantiR]
      exact isBST_flipTree hantiR (asn.hBST t)
    hShape := fun t => by
      change (dequeSeq T0Dual opsRDual t).map (fun _ => ()) =
        (dequeSeq (flipTree OrderDual.toDual init.tree) opsDual t).map (fun _ => ())
      rw [dequeSeq_flipTree hantiR, dequeSeq_flipTree hantiD,
        map_unit_flipTree, map_unit_flipTree, asn.hShape t]
    hCost := by
      change dequeSequenceCost T0Dual opsRDual =
        dequeSequenceCost (flipTree OrderDual.toDual init.tree) opsDual
      rw [dequeSequenceCost_flipTree hantiR, dequeSequenceCost_flipTree hantiD, asn.hCost]
    everPresentKeys := open Classical in asn.everPresentKeys.image (fun x => -x)
    hActiveSub := fun t => by
      open Classical in
      rw [dequeSeq_flipTree hantiR, keyFinset_flipTree]
      exact Finset.image_subset_iff.mpr (fun x hx =>
        Finset.mem_image_of_mem _ (asn.hActiveSub t hx))
    hEverCard := by
      open Classical in
      have hcard : (asn.everPresentKeys.image (fun x : ℝ => -x)).card = asn.everPresentKeys.card :=
        Finset.card_image_of_injective _ neg_injective
      have hnodes : initDual.tree.num_nodes = init.tree.num_nodes :=
        num_nodes_flipTree OrderDual.toDual init.tree
      have h_orig := asn.hEverCard
      rw [hcard, hpCountDual, heCountDual, hnodes]
      omega
    hSurviving := by
      open Classical in
      rw [dequeSeq_flipTree hantiR, keyFinset_flipTree, asn.hSurviving]
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hx, hL, hR⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by linarith, by linarith⟩
      · rintro ⟨⟨x, hx, rfl⟩, hL, hR⟩
        exact ⟨x, ⟨hx, by linarith, by linarith⟩, rfl⟩
    hPopOrder := by
      open Classical in
      dsimp only
      rw [popDeletedKeys_flipTree hantiR]
      refine ⟨?_, ?_, ?_⟩
      · have he_sort := asn.hEjectOrder.1
        generalize ejectDeletedKeys asn.T0 asn.opsR = es at he_sort
        induction es with
        | nil => simp
        | cons a rest ih =>
          obtain ⟨ha_gt, hrest⟩ := List.pairwise_cons.mp he_sort
          simp only [List.map_cons, List.pairwise_cons, List.mem_map]
          refine ⟨?_, ih hrest⟩
          rintro _ ⟨b, hb, rfl⟩
          exact neg_lt_neg (ha_gt b hb)
      · rw [List.length_map, asn.hEjectOrder.2.1, hpCountDual]
      · rw [list_toFinset_map, asn.hEjectOrder.2.2]
        ext y
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hx, hR⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by linarith⟩
        · rintro ⟨⟨x, hx, rfl⟩, hR⟩
          exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
    hEjectOrder := by
      open Classical in
      dsimp only
      rw [ejectDeletedKeys_flipTree hantiR]
      refine ⟨?_, ?_, ?_⟩
      · have hp_sort := asn.hPopOrder.1
        generalize popDeletedKeys asn.T0 asn.opsR = ps at hp_sort
        induction ps with
        | nil => simp
        | cons a rest ih =>
          obtain ⟨ha_lt, hrest⟩ := List.pairwise_cons.mp hp_sort
          simp only [List.map_cons, List.pairwise_cons, List.mem_map]
          refine ⟨?_, ih hrest⟩
          rintro _ ⟨b, hb, rfl⟩
          exact neg_lt_neg (ha_lt b hb)
      · rw [List.length_map, asn.hPopOrder.2.1, heCountDual]
      · rw [list_toFinset_map, asn.hPopOrder.2.2]
        ext y
        simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨hx, hL⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by linarith⟩
        · rintro ⟨⟨x, hx, rfl⟩, hL⟩
          exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
  }
  refine ⟨initDual,opsDual,asnDual,hValidDual,hpCountDual,?_⟩
  open Classical in
  unfold ThreeWayKeyAssignment.cPopU ThreeWayKeyAssignment.cEjectW
  apply Finset.sum_congr rfl
  intro i _
  have hisPop : (asnDual.opsR i).isPop = (asn.opsR i).isEject := isPop_flipOp _ (asn.opsR i)
  rw [hisPop]
  split_ifs with hej
  · have htree : asnDual.treeAt i.castSucc = flipTree (fun x => -x) (asn.treeAt i.castSucc) :=
      dequeSeq_flipTree hantiR asn.T0 asn.opsR i.castSucc
    rw [htree, popCascadePairs_flipTree, List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro p _
    have hmem_iff : ∀ z : ℝ, (-z ∈ asnDual.VL) ↔ (z ∈ asn.VR) := by
      intro z
      simp only [ThreeWayKeyAssignment.VL, ThreeWayKeyAssignment.VR, Finset.mem_filter,
        asnDual, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, hxz⟩, hle⟩
        have hzx : x = z := neg_injective hxz
        subst hzx
        exact ⟨hx, by linarith⟩
      · rintro ⟨hz, hge⟩
        exact ⟨⟨z, hz, rfl⟩, by linarith⟩
    simp [Function.comp, hmem_iff]
  · rfl

end DequeSplay.PinnedDual
