import SplayLaminar.RightCost
import SplayLaminar.PhysicalMaxArm
import SplayLaminar.LeftPhase
import Mathlib.Tactic

/-! A decreasing proper atom pays for every true visit, including the
genuine maximum pivots and their actual prior partners. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay.StaticPath
noncomputable section
variable (H : Execution)

theorem true_left_phase {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat} (closed : H.Closed R)
    (kept : (H.rowsOf R).Nonempty) {c l h u s : Nat} (span : H.AtomInterval (H.forkNames R) c l h)
    (endpt : H.LeftWitness R c u) (start : s∈H.atomOwners R c) (a b : Fin (H.dates+1))
    (ab : a ≤ b) (sa : s ≤ a.val) (bu : b.val ≤ u+1) :
    (∑i∈during a b,H.trueAtomVisits R c i) ≤ (32*C+1)*H.properBudget R c := by
  let cut := fun t : Fin (H.dates+1)=>H.fallingCut R c h t.val
  let A := during a b
  let work := fun i=>(rowHits H.initial H.word i l (cut i.castSucc)).length
  let far := fun i=>if H.word i<l then work i else 0
  let tax := fun i : Fin H.dates=>if i.val∈H.atomOwners R c then H.ownTax R i.val else 0
  have time (i : Fin H.dates) (im : i∈A) : i.val≤u := Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  let N:=H.initial.toKeyList.sum+h+l
  have bounded (k : Nat) (km : k∈H.initial) : k≤N := by
    have h0 : k≤H.initial.toKeyList.sum := List.single_le_sum (fun j _=>Nat.zero_le j) k (mem_iff_mem_toKeyList.1 km)
    dsimp [N]; omega
  have cap (i : Fin (H.dates+1)) : cut i≤N :=
    (H.cut_le_high R c h i.val).trans (by dsimp [N];omega)
  have legit := ArmWord.actual_max_block primitive H.initial H.word H.initialBST H.all_present bounded cut l
    (fun i=>H.ownTax R i.val) (by dsimp [N];omega) cap a b ab
    (fun i im out=>by
      have absent : i.val∉H.atomOwners R c := by
        intro own
        have current := H.own_at_upper closed kept span endpt (time i im) own
        change H.word i < l ∨ H.fallingCut R c h i.val<H.word i at out
        change l ≤ H.word i ∧ H.word i ≤ H.fallingCut R c h i.val at current
        omega
      exact (H.falling_succ ..).trans (ite_eq_right absent))
    (fun i im=>H.proper_outside_right closed kept span endpt start i (sa.trans (during_mem.1 im).1) (time i im))
    (fun i im lower high=>by
      have own := (H.left_own_iff closed kept span endpt i (time i im)).2 ⟨lower,high⟩
      have next:=H.next_left closed endpt own (time i im)
      obtain ⟨z,_,zl⟩:=next.1
      have pos : 0<H.word i:=Nat.zero_lt_of_lt (lt_of_IsBST_left _ _ _
        (subtree_ordered (request_branch (H.row_mem i.isLt)) H.inputBST) zl)
      have current (k : Nat) (mem : k∈(H.atDate i.val).state) : k≤N := by
        rw [H.state_agrees i] at mem
        exact Arm.seq_bounded bounded H.word i.castSucc k mem
      obtain ⟨m,pre,post,src,singles,_⟩:=H.max_transition i.isLt lower current next.2
      rw [H.state_agrees i] at pre post
      exact ⟨(H.falling_succ ..).trans ((ite_eq_left own).trans (min_eq_right (by omega : H.word i-1≤cut i.castSucc))),
        pos,m,pre,by rw [splaySeq_succ];exact post,src,singles⟩)
  let charges := fun i=>if H.word i<l then work i else if H.word i ≤ cut i.castSucc then H.ownTax R i.val else 0
  have split (i : Fin H.dates) (im : i∈A) : charges i ≤ far i+tax i := by
    by_cases ext : H.word i<l
    · simp [charges,far,ext]
    by_cases low : H.word i ≤ cut i.castSucc
    · have own := (H.left_own_iff closed kept span endpt i (time i im)).2 ⟨Nat.le_of_not_gt ext,low⟩
      simp [charges,far,tax,low,own,ext]
    · simp [charges,far,low,ext]
  have fee := sum_le_sum split
  rw [sum_add_distrib] at fee
  have farCap := H.left_phase closed kept span endpt start a b ab sa bu
  have ownCap := H.own_tax_sum A R c
  have initial := upper_population_mono H.initial.toKeyList (l:=l) (H.cut_le_high R c h a.val)
  rw [H.interval_mass span] at initial
  have counts (i : Fin H.dates) (im : i∈A) : work i=H.trueAtomVisits R c i :=
    H.range_census closed i (fun _=>H.left_range_hit closed kept span endpt i (time i im))
  rw [←sum_congr (s₁:=A) rfl counts]
  apply legit.trans (Nat.mul_le_mul_left _ ?_)
  change (H.initial.toKeyList.filter (inRange l (cut a))).length+(∑i∈A,charges i)≤_
  change (H.initial.toKeyList.filter (inRange l (cut a))).length≤H.atomSize _ c at initial
  change (∑i∈A,far i)≤_ at farCap
  change (∑i∈A,tax i)≤_ at ownCap
  dsimp only [properBudget]
  omega

#print axioms true_left_phase
end
end SplayLaminar.Preorder.Execution
