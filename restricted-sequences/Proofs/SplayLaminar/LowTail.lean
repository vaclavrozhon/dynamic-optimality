import SplayLaminar.ArmInvoice
import Mathlib.Tactic

namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay.Relaxed DequeSplay.StaticPath
noncomputable section
variable (H : Execution)

theorem tail_lower_increases (R : Finset Nat) (c z l t : Nat) : l ≤ H.lowerTail R c z l t := by
  induction t with
  | zero=>rfl
  | succ t ih =>rw [H.lower_tail_succ];split;exact ih.trans (le_max_left ..);exact ih

theorem tail_upper_decreases (R : Finset Nat) (c z h t : Nat) : H.upperTail R c z h t ≤ h := by
  induction t with
  | zero=>rfl
  | succ t ih =>rw [H.upper_tail_succ];split;exact (min_le_left ..).trans ih;exact ih

theorem true_low_tail {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat} (closed : H.Closed R)
    (kept : (H.rowsOf R).Nonempty) {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h)
    (km : k∈H.atomOwners R c) (a b : Fin (H.dates+1)) (ab : a ≤ b) (bk : b.val ≤ k)
    (inner : ∀i∈during a b,H.InsideOnly R c i) :
    (∑i∈during a b,(rowHits H.initial H.word i (H.lowerTail R c (H.row k).key l i.val) (H.row k).key).length)
      ≤ (32*C+1)*H.properBudget R c := by
  let z:=(H.row k).key
  let L:=fun t : Fin (H.dates+1)=>H.lowerTail R c z l t.val
  let A:=during a b
  have time (i : Fin H.dates) (im : i∈A) : i.val<k := (during_mem.1 im).2.trans_le bk
  have nodes (i : Fin H.dates) (im : i∈A) (y : Nat) (hit : y∈rowHits H.initial H.word i (L i.castSucc) z) :
      i.val∈H.rowsOf R ∧ H.Alive R c i.val y := by
    obtain ⟨raw,alive,_⟩ := (H.left_tail_hit closed kept span km i (time i im).le).1 hit
    exact ⟨H.retained_touch closed alive raw,alive⟩
  have stable (i : Fin H.dates) (im : i∈A) (out : H.word i < L i.castSucc ∨ z < H.word i) :
      L i.succ=L i.castSucc := H.tail_min_stable closed kept span km i (time i im) out
  have quiet (i : Fin H.dates) (im : i∈A) (out : H.word i < L i.castSucc) :
      rowHits H.initial H.word i (L i.castSucc) z=[] := H.tail_low_quiet closed kept span km i (time i im) (inner i im) out
  have own (i : Fin H.dates) (im : i∈A) (low : L i.castSucc ≤ H.word i) (high : H.word i ≤ z) :
      L i.succ=H.word i+1 ∧ ∃m : NearMatch,m.before=clip (H.word i) z (splaySeq H.initial H.word i.castSucc) ∧
        m.after=clip (H.word i+1) z (splaySeq H.initial H.word i.succ) ∧ m.sourceName=H.word i ∧ m.singles ≤ H.ownTax R i.val := by
    obtain ⟨move,noLeft⟩:=H.tail_min_data closed kept span km i (time i im) ⟨low,high⟩
    obtain ⟨m,pre,post,src,singles,_⟩:=H.min_transition i.isLt high noLeft
    rw [H.state_agrees i] at pre post
    exact ⟨move,m,pre,by rw [splaySeq_succ];exact post,src,singles⟩
  have raw := ArmWord.actual_min_block primitive H.initial H.word H.initialBST H.all_present L z
      (fun i=>H.ownTax R i.val) a b ab stable quiet own
  have reserves := Arm.proper_far_visits H.word H.initialBST H.all_present H.enumerates H.avoids231 H.word_injective L a b ab
    (fun i im=>(H.center_live closed kept span km (time i im).le).1)
    (fun i im above y ym=>H.visit_futures i (nodes i im y ym).2 (by
      have le: y≤z := (H.left_tail_hit closed kept span km i (time i im).le).1 ym |>.2.2
      omega))
    quiet stable (fun i im low high=>by
      obtain ⟨adv,m,pre,post,_,_⟩:=own i im low high
      exact ⟨adv,m,pre,post⟩)
  have kOrig := request_in (H.row_mem (mem_range.1 (mem_filter.1 (mem_filter.1 km).1).1))
  have origin : l≤z ∧ z≤h := (span.2 _ kOrig).2 (mem_filter.1 km).2
  apply H.arm_invoice R A (fun i=>L i.castSucc) (fun _=>z) (fun i=>z<H.word i) (fun i=>L i.castSucc≤H.word i)
    (H.interval_submass span (fun y _ range below=>⟨(H.tail_lower_increases ..).trans range,below.trans origin.2⟩)) nodes _ reserves raw
  intro i im noFar above
  have ownHere := (H.tail_min_iff closed kept span km i (time i im)).2 ⟨above,Nat.le_of_not_gt noFar⟩
  refine ⟨ownHere.1,?_⟩
  have hit := (H.left_tail_hit closed kept span km i (time i im).le).2 ⟨H.self_visits i,H.own_alive ownHere.1,ownHere.2.le⟩
  exact fun eq=>List.not_mem_nil (eq ▸ hit)

#print axioms true_low_tail
end
end SplayLaminar.Preorder.Execution
