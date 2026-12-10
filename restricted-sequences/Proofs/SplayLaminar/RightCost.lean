import SplayLaminar.ProperCensus
import SplayLaminar.PhysicalArm
import Mathlib.Tactic

namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay.StaticPath
noncomputable section
variable (H : Execution)

def properBudget (R : Finset Nat) (c : Nat) :=
  let D:=H.forkNames R
  let K:=H.rowsOf R
  4*H.atomSize D c+9*H.atomDates D K c+H.atomPartners D K c+H.atomHistory D K c+H.atomRetirements D R c

theorem true_right_phase {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat} (closed : H.Closed R)
    (kept : (H.rowsOf R).Nonempty) {c l h u s : Nat} (span : H.AtomInterval (H.forkNames R) c l h)
    (endpt : H.RightWitness R c u) (start : s∈H.atomOwners R c) (a b : Fin (H.dates+1))
    (ab : a ≤ b) (sa : s ≤ a.val) (bu : b.val ≤ u+1) :
    (∑i∈during a b,H.trueAtomVisits R c i) ≤ (32*C+1)*H.properBudget R c := by
  let cut := fun t : Fin (H.dates+1)=>H.risingCut R c l t.val
  let A := during a b
  let work := fun i=>(rowHits H.initial H.word i (cut i.castSucc) h).length
  let far := fun i=>if h<H.word i then work i else 0
  let tax := fun i : Fin H.dates=>if i.val∈H.atomOwners R c then H.ownTax R i.val else 0
  have time (i : Fin H.dates) (im : i∈A) : i.val≤u := Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have legit := ArmWord.actual_min_block primitive H.initial H.word H.initialBST H.all_present cut h (fun i=>H.ownTax R i.val) a b ab
    (fun i im out=>by
      have absent : i.val∉H.atomOwners R c := by
        intro own
        have current := H.own_at_cut closed kept span endpt (time i im) own
        change H.word i < H.risingCut R c l i.val ∨ h<H.word i at out
        change H.risingCut R c l i.val ≤ H.word i ∧ H.word i ≤ h at current
        omega
      exact (H.rising_succ ..).trans (ite_eq_right absent))
    (fun i im=>H.proper_outside_left closed kept span endpt start i (sa.trans (during_mem.1 im).1) (time i im))
    (fun i im lower high=>H.right_owns_source closed kept span endpt i (time i im) ⟨lower,high⟩)
  let charges := fun i=>if h<H.word i then work i else if cut i.castSucc ≤ H.word i then H.ownTax R i.val else 0
  have split (i : Fin H.dates) (im : i∈A) : charges i ≤ far i+tax i := by
    by_cases ext : h<H.word i
    · simp [charges,far,ext]
    by_cases low : cut i.castSucc ≤ H.word i
    · have own := (H.proper_own_iff closed kept span endpt i (time i im)).2 ⟨low,Nat.le_of_not_gt ext⟩
      simp [charges,far,tax,low,own,ext]
    · simp [charges,far,low,ext]
  have fee := sum_le_sum split
  rw [sum_add_distrib] at fee
  have farCap := H.right_phase closed kept span endpt start a b ab sa bu
  have ownCap := H.own_tax_sum A R c
  have initial := range_population_mono H.initial.toKeyList (h:=h) (H.base_le_cut R c l a.val)
  rw [H.interval_mass span] at initial
  have counts (i : Fin H.dates) (im : i∈A) : work i=H.trueAtomVisits R c i :=
    H.range_census closed i (fun _=>H.proper_range_hit closed kept span endpt i (time i im))
  rw [←sum_congr (s₁:=A) rfl counts]
  apply legit.trans (Nat.mul_le_mul_left _ ?_)
  change (H.initial.toKeyList.filter (inRange (cut a) h)).length+(∑i∈A,charges i)≤_
  change (H.initial.toKeyList.filter (inRange (cut a) h)).length≤H.atomSize _ c at initial
  change (∑i∈A,far i)≤_ at farCap
  change (∑i∈A,tax i)≤_ at ownCap
  dsimp only [properBudget]
  omega

#print axioms true_right_phase
end
end SplayLaminar.Preorder.Execution
