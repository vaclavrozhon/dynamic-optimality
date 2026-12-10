import SplayLaminar.RisingCut
import SplayLaminar.ProperArm
import Mathlib.Tactic

/-! A full native estimate for the outward queries in an actual
nonfork atom whose remaining exterior queries come from the right. All
inputs are genuine retained pivot dates and one witnessed true site. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay.Relaxed
noncomputable section
variable (H : Execution)

theorem alive_earlier {R : Finset Nat} {c t u x : Nat} (tu : t≤u) (live : H.Alive R c u x) :
    H.Alive R c t x := by
  obtain ⟨col,v,vm,uv,h⟩:=live
  exact ⟨col,v,vm,tu.trans uv,h⟩

theorem cut_active {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u t : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.RightWitness R c u)
    (tu : t≤u) : H.risingCut R c l t≤h := by
  obtain ⟨z,live,touch⟩ := endpt.target
  have valid := mem_range.1 (mem_filter.1 (H.retained_touch closed live touch)).1
  have bounds := (H.rising_live closed kept span endpt (tu.trans (Nat.le_succ _)) (H.on_input valid touch)).1 (H.alive_earlier tu live)
  exact bounds.1.trans bounds.2

theorem proper_own_iff {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.RightWitness R c u)
    (i : Fin H.dates) (iu : i.val≤u) :
    i.val∈H.atomOwners R c ↔ H.risingCut R c l i.val≤H.word i ∧ H.word i≤h := by
  constructor
  · exact H.own_at_cut closed kept span endpt iu
  · intro range
    have live := (H.rising_live closed kept span endpt (iu.trans (Nat.le_succ _))
      (request_in (H.row_mem i.isLt))).2 range
    have touch : H.word i∈(H.atDate i.val).hits := by
      rw [H.frame_shape i.isLt];exact List.mem_append_right _ List.mem_cons_self
    exact mem_filter.2 ⟨H.retained_touch closed live touch,live.1⟩

theorem range_population_mono (xs : List Nat) {l u h : Nat} (lu : l≤u) :
    (xs.filter (inRange u h)).length≤(xs.filter (inRange l h)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ua : u≤a <;> by_cases la : l≤a <;> by_cases ah : a≤h <;>
      simp [List.filter_cons,inRange,ua,la,ah] <;> omega

theorem right_phase {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u s : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.RightWitness R c u)
    (start : s∈H.atomOwners R c) (a b : Fin (H.dates+1)) (ab : a≤b) (sa : s≤a.val) (bu : b.val≤u+1) :
    (∑i∈during a b,if h<H.word i then (rowHits H.initial H.word i (H.risingCut R c l i.val) h).length else 0) ≤
      3*H.atomSize (H.forkNames R) c + 7*H.atomDates (H.forkNames R) (H.rowsOf R) c +
        H.atomPartners (H.forkNames R) (H.rowsOf R) c := by
  let cut := fun t : Fin (H.dates+1)=>H.risingCut R c l t.val
  let A := during a b
  have time (i : Fin H.dates) (im : i∈A) : i.val≤u := Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have hit (i : Fin H.dates) (im : i∈A) (y : Nat) (ym : y∈rowHits H.initial H.word i (cut i.castSucc) h) :
      i.val∈H.rowsOf R ∧ H.Alive R c i.val y := by
    obtain ⟨vis,live⟩ := (H.proper_range_hit closed kept span endpt i (time i im)).1 ym
    exact ⟨H.retained_touch closed live vis,live⟩
  have iffOwn (i : Fin H.dates) (im : i∈A) :
      i.val∈H.atomOwners R c ↔ cut i.castSucc≤H.word i ∧ H.word i≤h := H.proper_own_iff closed kept span endpt i (time i im)
  have move (i : Fin H.dates) : cut i.succ=(if i.val∈H.atomOwners R c then max (cut i.castSucc) (H.word i+1) else cut i.castSucc) :=
    H.rising_succ .. 
  have actual := Arm.proper_far_visits H.word H.initialBST H.all_present H.enumerates H.avoids231 H.word_injective cut a b ab
    (fun i im=>H.cut_active closed kept span endpt (time i im))
    (fun i im beyond y ym=>H.visit_futures i (hit i im y ym).2 (by
      intro eq
      have bound := ((H.rising_live closed kept span endpt ((time i im).trans (Nat.le_succ _))
        (H.on_input i.isLt ((H.proper_range_hit closed kept span endpt i (time i im)).1 ym).1)).1 (hit i im y ym).2).2
      omega))
    (fun i im=>H.proper_outside_left closed kept span endpt start i (sa.trans (during_mem.1 im).1) (time i im))
    (fun i im out=>by
      rw [move,ite_eq_right]
      intro own
      obtain ⟨a,b⟩ := (iffOwn i im).1 own
      omega)
    (fun i im valid pos=>by
      have own := (iffOwn i im).2 ⟨valid,pos⟩
      rw [move,ite_eq_left own,max_eq_right (valid.trans (Nat.le_succ _))]
      obtain ⟨_,left⟩ := H.next_right closed endpt own (time i im)
      obtain ⟨m,pre,post,_,_,_⟩ := H.min_transition i.isLt pos left
      rw [H.state_agrees i] at pre post
      exact ⟨rfl,m,pre,by rw [splaySeq_succ];exact post⟩)
  let pos := fun i : Fin H.dates=>positive H.initial H.word i (cut i.castSucc) h
  let fee := fun i : Fin H.dates=>(receiptKeys H.initial H.word i (cut i.castSucc) h).card
  have charges (i : Fin H.dates) (im : i∈A) : (if h<H.word i then 7*pos i+fee i else if cut i.castSucc≤H.word i then 5 else 0)≤7*pos i+fee i := by
    by_cases right : h<H.word i
    · simp [right]
    by_cases lower : cut i.castSucc≤H.word i
    · have self : H.word i∈(H.atDate i.val).hits := by rw [H.frame_shape i.isLt];exact List.mem_append_right _ List.mem_cons_self
      have own := (iffOwn i im).2 ⟨lower,Nat.le_of_not_gt right⟩
      have ownLive : H.Alive R c i.val (H.word i) :=
        ⟨(mem_filter.1 own).2,i.val,(mem_filter.1 own).1,le_rfl,(mem_filter.1 (mem_filter.1 own).1).2,.inl rfl⟩
      have contact := (H.proper_range_hit closed kept span endpt i (time i im)).2 ⟨self,ownLive⟩
      have nonempty : rowHits H.initial H.word i (cut i.castSucc) h≠[] := fun eq=>List.not_mem_nil (eq ▸ contact)
      have single : pos i=1 := ite_eq_right nonempty
      simp [right,lower,single];omega
    · simp [right,lower]
  have sum := sum_le_sum charges
  rw [sum_add_distrib,←Finset.mul_sum] at sum
  have visits := H.interval_positive_sum A R c _ (fun _=>h) hit
  have fees := H.interval_receipt_sum A (H.forkNames R) (H.rowsOf R) c _ (fun _=>h)
    (fun i im y ym=>⟨(hit i im y ym).1,(hit i im y ym).2.1⟩)
  have pop := range_population_mono H.initial.toKeyList (h:=h) (H.base_le_cut R c l a.val)
  rw [H.interval_mass span] at pop
  calc
    _ ≤ _ := actual
    _ ≤ 3*H.atomSize (H.forkNames R) c+(7*(∑i∈A,pos i)+∑i∈A,fee i) :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 pop) sum
    _ ≤ _ := by
      rw [←Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 7 visits) _) fees

#print axioms right_phase
end
end SplayLaminar.Preorder.Execution
