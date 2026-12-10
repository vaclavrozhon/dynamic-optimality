import Splay.CompilerPinnedProject
import Splay.CompilerPinnedShelter
import Splay.CompilerPinnedTree

/-! This module strengthens the per-row statement of `sim_single_step` in
Google/MWYZ's Solution/EmptyingMod1.lean (Apache-2.0, pinned Dec 5 2026).
The PUSH and POP projection calculations below adapt that source proof.
The opposite-end cases return concrete native matchings and sheltered
promotions, which our finite root-only compiler handles. -/
namespace DequeSplay.RightCompiler.Pinned
open SplayTree Solution.EmptyingMod1.EmptyingSimInternal

private theorem exact_pop {a b : BinaryTree Nat} {P x fee : Nat} (bst : a.IsBST)
    (valid : ValidOneSidedOps P a [.pop x]) (next : [OneSidedOp.pop x].foldl OneSidedOp.step a=b)
    (quantity : oneSidedCascadeCost a [.pop x]=fee) :
    ∃i k,Row (tree a) (tree b) i 1 k fee := by
  have min : a.minKey?=some x := valid.1.2
  have e : tree b=(tree a).pop := next ▸ (tree_pop a bst)
  have cost : fee=Op.nativePairs (tree a) (.pop x) :=
    (by simpa [oneSidedCascadeCost,OneSidedOp.cascadeRots] using quantity.symm : fee=(popCascadePairs a).length) |>.trans (pairs a x)
  rw [e,cost]
  exact ⟨0,0,.pop ((tree_min a).trans min)⟩

private theorem exact_push {a b : BinaryTree Nat} {P x fee : Nat}
    (valid : ValidOneSidedOps P a [.push x]) (next : [OneSidedOp.push x].foldl OneSidedOp.step a=b)
    (quantity : oneSidedCascadeCost a [.push x]=fee) :
    ∃i k,Row (tree a) (tree b) i 0 k fee := by
  have e : tree b=.node x .nil (tree a) := by rw [←next];rfl
  have z : 0=fee:=quantity
  rw [e,←z]
  refine ⟨1,0,.push ?_⟩
  intro v mem
  rw [tree_inorder] at mem
  exact valid.1.2.2 v (BinaryTree.mem_iff_mem_toKeyList.mpr mem)

private theorem exact_quiet {a b : BinaryTree Nat} {fee : Nat}
    (next : ([]:List OneSidedOp).foldl OneSidedOp.step a=b) (quantity : oneSidedCascadeCost a []=fee) :
    ∃i k,Row (tree a) (tree b) i 0 k fee := by
  change a=b at next
  change 0=fee at quantity
  rw [←next,←quantity];exact ⟨0,0,.quiet _⟩

theorem source_row (h_3_2 : Ty_lem_3_2)
    {α : Type} [LinearOrder α] {m : Nat} {init : BST α} {ops : Fin m → DequeOp α}
    (asn : ThreeWayKeyAssignment init ops) (i : Fin m) :
    ∃j k,Row (tree (simTreeAt asn i.castSucc)) (tree (simTreeAt asn i.succ)) j
      (if (asn.opsR i).isPop then 1 else 0) k
      (open Classical in if (asn.opsR i).isPop then
        ((popCascadePairs (asn.treeAt i.castSucc)).filter (fun p => p.1∈asn.VL ∧ p.2∈asn.VL)).length else 0) := by
  have htree_step : asn.treeAt i.succ = (asn.opsR i).step (asn.treeAt i.castSucc) :=
    dequeSeq_succ asn.T0 asn.opsR i
  have hT_bst : (asn.treeAt i.castSucc).IsBST := asn.hBST i.castSucc
  have hT'_bst : (asn.treeAt i.succ).IsBST := asn.hBST i.succ
  have hvalR : (asn.opsR i).Valid (asn.treeAt i.castSucc) := asn.hValidR i
  have htail_step :
      tailInjectKeysR asn i.val =
        match injectVLKey? asn i with
        | some z => z :: tailInjectKeysR asn (i.val + 1)
        | none => tailInjectKeysR asn (i.val + 1) := by
    unfold tailInjectKeysR
    rw [drop_finRange_cons i.isLt, List.filterMap_cons]
    simp only [Fin.eta]
    cases injectVLKey? asn i <;> rfl
  rcases hop : asn.opsR i with _ | y | _ | z
  · -- Case `.pop`
    rw [hop] at hvalR htree_step
    have hinj_none : injectVLKey? asn i = none := by simp [injectVLKey?, hop]
    have htail_eq : tailRanks asn i.val = tailRanks asn i.succ.val := by
      unfold tailRanks
      rw [htail_step, hinj_none]
      rfl
    let C := rightChain (tailRanks asn i.val)
    obtain ⟨q, hmin⟩ := exists_minKey_of_ne_nil hvalR
    have hmin' : (dequeSeq asn.T0 asn.opsR i.castSucc).minKey? = some q := hmin
    have hq_pKeys : q ∈ popDeletedKeys asn.T0 asn.opsR := by
      simp only [popDeletedKeys, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨i, by simp [hop, DequeOp.isPop, hmin']⟩
    have hq_VL : q ∈ asn.VL := (mem_VL_iff_mem_pKeys asn q).mpr hq_pKeys
    have hqL : q ≤ asn.Lm := by
      unfold ThreeWayKeyAssignment.VL at hq_VL
      exact (Finset.mem_filter.mp hq_VL).2
    have hq_memU : q ∈ asn.U i.castSucc :=
      (mem_projL_iff asn.Lm hT_bst q).mpr ⟨mem_of_minKey hmin, hqL⟩
    have hU_ne : asn.U i.castSucc ≠ .nil := BinaryTree.ne_nil_of_mem q hq_memU
    have hsimU_ne : simU asn i.castSucc ≠ .nil := mt (map_eq_nil_iff _ _).mp hU_ne
    have hU_min : (asn.U i.castSucc).minKey? = some q := by
      obtain ⟨mU, hmU⟩ := exists_minKey_of_ne_nil hU_ne
      have hmU_mem : mU ∈ asn.U i.castSucc := mem_of_minKey hmU
      have hmU_T : mU ∈ asn.treeAt i.castSucc := (mem_projL_iff asn.Lm hT_bst mU).mp hmU_mem |>.1
      have hq_le_mU : q ≤ mU := minKey_le_of_mem hT_bst hmin hmU_T
      have hmU_le_q : mU ≤ q := minKey_le_of_mem (isBST_projL asn.Lm hT_bst) hmU hq_memU
      rw [le_antisymm hmU_le_q hq_le_mU] at hmU
      exact hmU
    have hsim_min : (simTreeAt asn i.castSucc).minKey? = some (rankVL asn q) := by
      unfold simTreeAt
      simp only [Fin.val_castSucc]
      rw [minKey_rightSpineConcat_of_ne_nil C hsimU_ne, simU, minKey_map, hU_min]
      rfl
    have hsim_ne : simTreeAt asn i.castSucc ≠ .nil := by
      intro hnil
      rw [hnil] at hsim_min
      simp [BinaryTree.minKey?] at hsim_min
    have hpop_eq : SplayTree.pop (asn.treeAt i.castSucc) = popCascade (asn.treeAt i.castSucc) :=
      (h_3_2 (asn.treeAt i.castSucc) hT_bst hvalR).1.2.2.2.2
    have hls_T_sort : ((leftSpine (asn.treeAt i.castSucc)).tail).Pairwise (· < ·) :=
      (pairwise_leftSpine hT_bst).tail
    have hls_U_tail :
        (open Classical in
          ((leftSpine (asn.treeAt i.castSucc)).tail).filter (fun x => decide (x ≤ asn.Lm))) =
        (leftSpine (asn.U i.castSucc)).tail := by
      open Classical in
      unfold ThreeWayKeyAssignment.U
      rw [leftSpine_projL asn.Lm hT_bst]
      cases hlsT : leftSpine (asn.treeAt i.castSucc) with
      | nil => simp
      | cons v0 rest =>
        have hv0_mem : v0 ∈ asn.treeAt i.castSucc :=
          mem_leftSpine (by rw [hlsT]; exact List.mem_cons_self)
        have hls_sort_full := pairwise_leftSpine hT_bst
        rw [hlsT] at hls_sort_full
        have hv0_le_q : v0 ≤ q := by
          have hhead_ls : ∀ t : BinaryTree ℝ, (leftSpine t).head? = t.minKey? := by
            intro t
            induction t with
            | nil => rfl
            | node k l r ihl _ =>
              simp only [leftSpine, BinaryTree.minKey?]
              cases hll : leftSpine l with
              | nil =>
                rw [hll] at ihl
                simp only [List.head?_nil] at ihl
                rw [← ihl]; rfl
              | cons a as =>
                rw [hll] at ihl
                simp only [List.head?_cons] at ihl
                rw [← ihl]; rfl
          have hv0_eq := hhead_ls (asn.treeAt i.castSucc)
          rw [hlsT, hmin] at hv0_eq
          simp only [List.head?_cons, Option.some.injEq] at hv0_eq
          exact le_of_eq hv0_eq
        have hv0L : v0 ≤ asn.Lm := le_trans hv0_le_q hqL
        simp [hv0L]
    obtain ⟨hadj_eq, hproj_fold⟩ :=
      adjacentPairs_filter_le_and_projL asn.Lm ((leftSpine (asn.treeAt i.castSucc)).tail)
        hls_T_sort (spliceMin (asn.treeAt i.castSucc)) (isBST_spliceMin hT_bst)
    have hU_succ : asn.U i.succ = popCascade (asn.U i.castSucc) := by
      unfold ThreeWayKeyAssignment.U
      rw [htree_step, DequeOp.step, hpop_eq]
      unfold popCascade popCascadePairs
      change projL asn.Lm _ = _
      rw [hproj_fold, hls_U_tail, projL_spliceMin asn.Lm hT_bst hmin hqL]
      rfl
    have hmono : ∀ a ∈ (asn.VL : Set ℝ), ∀ b ∈ (asn.VL : Set ℝ), a < b → rankVL asn a < rankVL asn b :=
      fun a ha b hb hab => rankVL_lt_of_lt asn ha hb hab
    have hU_S : ∀ u ∈ asn.U i.castSucc, u ∈ (asn.VL : Set ℝ) :=
      fun u hu => mem_VL_of_mem_U asn i.castSucc hu
    have hsimU_bst := (simTreeAt_props asn i.castSucc).1
    apply exact_pop (P:=popCount ops) (x:=rankVL asn q) (simTreeAt_props asn i.castSucc).2.1
    · exact ⟨⟨hsim_ne, hsim_min⟩, trivial⟩
    · simp only [List.foldl_cons, List.foldl_nil, OneSidedOp.step]
      unfold simTreeAt
      simp only [Fin.val_castSucc]
      rw [popCascade_rightSpineConcat_of_ne_nil C hsimU_bst hsimU_ne]
      unfold simU
      dsimp only [C]
      rw [popCascade_map_of_strictMonoOn hmono hU_S, ← hU_succ, htail_eq]
    · simp only [oneSidedCascadeCost, OneSidedOp.cascadeRots, Nat.add_zero, DequeOp.isPop, ↓reduceIte]
      have hcp_concat : popCascadePairs (simTreeAt asn i.castSucc) = popCascadePairs (simU asn i.castSucc) := by
        unfold simTreeAt popCascadePairs
        simp only [Fin.val_castSucc]
        rw [leftSpine_rightSpineConcat_of_ne_nil C hsimU_ne]
      rw [hcp_concat, simU, popCascadePairs_map, List.length_map]
      open Classical in
      have hcp_U : popCascadePairs (asn.U i.castSucc) =
          (popCascadePairs (asn.treeAt i.castSucc)).filter (fun p => decide (p.1 ≤ asn.Lm ∧ p.2 ≤ asn.Lm)) := by
        unfold popCascadePairs
        rw [← hls_U_tail]
        exact hadj_eq
      rw [hcp_U]
      congr 1
      apply List.filter_congr
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_of_mem_adjacentPairs hp
      have hp1_ever : p.1 ∈ asn.everPresentKeys :=
        asn.hActiveSub i.castSucc ((mem_keyFinset_iff _ p.1).mpr (mem_leftSpine (List.mem_of_mem_tail hp1)))
      have hp2_ever : p.2 ∈ asn.everPresentKeys :=
        asn.hActiveSub i.castSucc ((mem_keyFinset_iff _ p.2).mpr (mem_leftSpine (List.mem_of_mem_tail hp2)))
      simp [ThreeWayKeyAssignment.VL, Finset.mem_filter, hp1_ever, hp2_ever]
  · -- Case `.push y`
    rw [hop] at hvalR htree_step
    have hinj_none : injectVLKey? asn i = none := by simp [injectVLKey?, hop]
    have htail_eq : tailRanks asn i.val = tailRanks asn i.succ.val := by
      unfold tailRanks
      rw [htail_step, hinj_none]
      rfl
    by_cases hyL : y ≤ asn.Lm
    · have hy_succ : y ∈ asn.treeAt i.succ := by
        rw [htree_step]; exact .here
      have hy_VL : y ∈ asn.VL := by
        open Classical in
        exact Finset.mem_filter.mpr
          ⟨asn.hActiveSub i.succ ((mem_keyFinset_iff _ y).mpr hy_succ), hyL⟩
      obtain ⟨hy1, hy2⟩ := rankVL_bounds asn hy_VL
      have hbst_push : (BinaryTree.node y .nil (asn.treeAt i.castSucc)).IsBST := by
        have h := htree_step ▸ hT'_bst
        simpa [DequeOp.step, SplayTree.push] using h
      have hU_succ : asn.U i.succ = .node y .nil (asn.U i.castSucc) := by
        unfold ThreeWayKeyAssignment.U
        rw [htree_step]
        exact projL_node_le asn.Lm y .nil (asn.treeAt i.castSucc) hbst_push hyL
      have hy_U_succ : y ∈ asn.U i.succ := by rw [hU_succ]; exact .here
      apply exact_push (P:=popCount ops) (x:=rankVL asn y)
      · refine ⟨⟨hy1, hy2, ?_⟩, trivial⟩
        intro k hk
        rw [simTreeAt, mem_rightSpineConcat_iff] at hk
        rcases hk with hkU | hkC
        · obtain ⟨uR, huR, rfl⟩ := (mem_map_iff _ _ _).mp hkU
          have hu_T : uR ∈ asn.treeAt i.castSucc := (mem_projL_iff asn.Lm hT_bst uR).mp huR |>.1
          exact rankVL_lt_of_lt asn hy_VL (mem_VL_of_mem_U asn i.castSucc huR) (hvalR uR hu_T)
        · rw [mem_rightChain_iff, tailRanks, List.mem_map] at hkC
          obtain ⟨zR, hzR, rfl⟩ := hkC
          have hzR_succ : zR ∈ tailInjectKeysR asn (i.val + 1) := by
            simp only [Fin.val_castSucc] at hzR
            rw [htail_step, hinj_none] at hzR
            exact hzR
          obtain ⟨hz_VL, j, hij, hop_j, hzL⟩ := mem_tailInjectKeysR_props asn hzR_succ
          exact rankVL_lt_of_lt asn hy_VL hz_VL
            (lt_of_mem_U_before_inject asn j zR hop_j hzL i.succ hij y hy_U_succ)
      · unfold simTreeAt simU
        simp only [List.foldl_cons, List.foldl_nil, OneSidedOp.step, SplayTree.push,
          Fin.val_castSucc, hU_succ, htail_eq]
        rfl
      · simp [oneSidedCascadeCost, OneSidedOp.cascadeRots, DequeOp.isPop]
    · have hy_gt : asn.Lm < y := lt_of_not_ge hyL
      have hbst_push : (BinaryTree.node y .nil (asn.treeAt i.castSucc)).IsBST := by
        have h := htree_step ▸ hT'_bst
        simpa [DequeOp.step, SplayTree.push] using h
      have hU_succ_nil : asn.U i.succ = .nil := by
        unfold ThreeWayKeyAssignment.U
        rw [htree_step]
        exact projL_node_gt asn.Lm y .nil (asn.treeAt i.castSucc) hbst_push hy_gt
      have hU_prev_nil : asn.U i.castSucc = .nil := by
        apply BinaryTree.eq_nil_of_toKeyList_eq_nil
        cases hkl : (asn.U i.castSucc).toKeyList with
        | nil => rfl
        | cons u us =>
          exfalso
          have hu_U : u ∈ asn.U i.castSucc :=
            BinaryTree.mem_iff_mem_toKeyList.mpr (by rw [hkl]; exact List.mem_cons_self)
          obtain ⟨hu_T, huL⟩ := (mem_projL_iff asn.Lm hT_bst u).mp hu_U
          exact absurd huL (not_le.mpr (lt_trans hy_gt (hvalR u hu_T)))
      apply exact_quiet
      · simp [simTreeAt, simU, hU_succ_nil, hU_prev_nil, htail_eq]
      · simp [oneSidedCascadeCost, DequeOp.isPop]
  · -- Case `.eject`
    rw [hop] at hvalR htree_step
    have hinj_none : injectVLKey? asn i = none := by simp [injectVLKey?, hop]
    have htail_eq : tailRanks asn i.val = tailRanks asn i.succ.val := by
      unfold tailRanks
      rw [htail_step, hinj_none]
      rfl
    let T := asn.treeAt i.castSucc
    let C := rightChain (tailRanks asn i.val)
    obtain ⟨q, hmax⟩ := exists_maxKey_of_ne_nil hvalR
    have hmax' : (dequeSeq asn.T0 asn.opsR i.castSucc).maxKey? = some q := hmax
    have hq_eKeys : q ∈ ejectDeletedKeys asn.T0 asn.opsR := by
      simp only [ejectDeletedKeys, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨i, by simp [hop, DequeOp.isEject, hmax']⟩
    have hq_VR : asn.Rm ≤ q := by
      open Classical in
      have hmem : q ∈ (ejectDeletedKeys asn.T0 asn.opsR).toFinset := List.mem_toFinset.mpr hq_eKeys
      rw [asn.hEjectOrder.2.2] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have hLm_lt_q : asn.Lm < q := lt_of_lt_of_le asn.hLmRm hq_VR
    have hsp_proj : projL asn.Lm (spliceMax T) = asn.U i.castSucc :=
      projL_spliceMax_of_gt asn.Lm hT_bst hmax hLm_lt_q
    have hej_eq : SplayTree.eject T = ejectCascade T :=
      (h_3_2 T hT_bst hvalR).2.2.2.2.2
    have hnext : asn.treeAt i.succ=ejectCascade T := by simpa [DequeOp.step,hej_eq,T] using htree_step
    obtain ⟨k,run⟩:=eject_row asn.Lm (rankVL asn) C T hT_bst (hnext ▸ hT'_bst) q hmax hLm_lt_q
    refine ⟨0,k,?_⟩
    change Row (view asn.Lm (rankVL asn) C T)
      (view asn.Lm (rankVL asn) (rightChain (tailRanks asn i.succ.val)) (asn.treeAt i.succ)) 0 0 k 0
    rw [hnext,←htail_eq]
    exact run
  · -- Case `.inject z`
    rw [hop] at hvalR htree_step
    by_cases hzL : z ≤ asn.Lm
    · have hinj_some : injectVLKey? asn i = some z := by simp [injectVLKey?, hop, hzL]
      have htail_cons : tailRanks asn i.val = rankVL asn z :: tailRanks asn i.succ.val := by
        unfold tailRanks
        rw [htail_step, hinj_some, List.map_cons]
        rfl
      have hT_all_le : ∀ u ∈ asn.treeAt i.castSucc, u ≤ asn.Lm :=
        fun u hu => le_trans (le_of_lt (hvalR u hu)) hzL
      have hU_prev_eq : restrictTree (asn.treeAt i.castSucc) {x | x ≤ asn.Lm} = asn.treeAt i.castSucc :=
        restrictTree_eq_self_of_forall _ _ hT_all_le
      have hbst_inj : (BinaryTree.node z (asn.treeAt i.castSucc) .nil).IsBST := by
        have h := htree_step ▸ hT'_bst
        simpa [DequeOp.step, SplayTree.inject] using h
      have hU_succ : asn.U i.succ = .node z (asn.U i.castSucc) .nil := by
        unfold ThreeWayKeyAssignment.U
        rw [htree_step, DequeOp.step, SplayTree.inject]
        change projL asn.Lm (.node z (asn.treeAt i.castSucc) .nil) = _
        rw [projL_node_le asn.Lm z (asn.treeAt i.castSucc) .nil hbst_inj hzL, projL_nil, hU_prev_eq]
      let C' := rightChain (tailRanks asn i.succ.val)
      have hsim_prev : simTreeAt asn i.castSucc =
          rightSpineConcat (simU asn i.castSucc) (.node (rankVL asn z) .nil C') := by
        simp [simTreeAt, htail_cons, rightChain, C']
      have hsim_succ : simTreeAt asn i.succ =
          .node (rankVL asn z) (simU asn i.castSucc) C' := by
        unfold simTreeAt simU
        rw [hU_succ]
        rfl
      obtain ⟨k,run⟩:=sheltered_row (simU asn i.castSucc) (rankVL asn z) C'
      refine ⟨0,k,?_⟩
      change Row (tree (simTreeAt asn i.castSucc)) (tree (simTreeAt asn i.succ)) 0 0 k 0
      rw [hsim_prev,hsim_succ];exact run
    · have hinj_none : injectVLKey? asn i = none := by simp [injectVLKey?, hop, hzL]
      have htail_eq : tailRanks asn i.val = tailRanks asn i.succ.val := by
        unfold tailRanks
        rw [htail_step, hinj_none]
        rfl
      have hz_gt : asn.Lm < z := lt_of_not_ge hzL
      have hbst_inj : (BinaryTree.node z (asn.treeAt i.castSucc) .nil).IsBST := by
        have h := htree_step ▸ hT'_bst
        simpa [DequeOp.step, SplayTree.inject] using h
      have hU_succ : asn.U i.succ = asn.U i.castSucc := by
        unfold ThreeWayKeyAssignment.U
        rw [htree_step, DequeOp.step, SplayTree.inject]
        exact projL_node_gt asn.Lm z (asn.treeAt i.castSucc) .nil hbst_inj hz_gt
      apply exact_quiet
      · simp [simTreeAt, simU, hU_succ, htail_eq]
      · simp [oneSidedCascadeCost, DequeOp.isPop]

end DequeSplay.RightCompiler.Pinned
