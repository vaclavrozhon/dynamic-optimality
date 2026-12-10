import SplayLaminar.LeftCost
import SplayLaminar.TailRows

/-! The upper half of the last surviving atom, including its pending owner.
Only the local matching is reflected, keeping the real search dates and the
historical partners of the original preorder. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay.StaticPath DequeSplay.Relaxed
noncomputable section
variable (H : Execution)

theorem upper_tail_le (R : Finset Nat) (c z h t : Nat) : H.upperTail R c z h t ≤ h := by
  induction t with
  | zero => rfl
  | succ t ih => rw [H.upper_tail_succ];split <;> omega

private theorem tail_population {R : Finset Nat} {c l h k : Nat}
    (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c) (t : Nat) :
    (H.initial.toKeyList.filter (inRange (H.row k).key (H.upperTail R c (H.row k).key h t))).length ≤ H.atomSize (H.forkNames R) c := by
  have present := request_in (H.row_mem (mem_range.1 (mem_filter.1 (mem_filter.1 km).1).1))
  have center := (span.2 _ present).2 (H.own_alive km).1
  rw [←H.interval_mass span]
  exact (upper_population_mono _ (l:=(H.row k).key) (H.upper_tail_le ..)).trans
    (range_population_mono _ center.1)

private theorem upper_tail_match {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k N : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (bounded : ∀v∈H.initial,v≤N) (i : Fin H.dates) (ik : i.val<k)
    (lo : (H.row k).key≤H.word i) (hi : H.word i≤H.upperTail R c (H.row k).key h i.val) :
    H.upperTail R c (H.row k).key h (i.val+1) = H.word i-1 ∧ 0<H.word i ∧
    ∃m : NearMatch, m.before=clip (N-H.word i) (N-(H.row k).key) (invT N (splaySeq H.initial H.word i.castSucc)) ∧
      m.after=clip (N-H.word i+1) (N-(H.row k).key) (invT N (splaySeq H.initial H.word i.succ)) ∧
      m.sourceName=N-H.word i ∧ m.singles≤H.ownTax R i.val := by
  have data := H.tail_max_data closed kept span km i ik ⟨lo,hi⟩
  have pos := ((H.tail_max_iff closed kept span km i ik).2 ⟨lo,hi⟩).2
  have current (v : Nat) (mem : v∈(H.atDate i.val).state) : v≤N := by
    rw [H.state_agrees i] at mem
    exact Arm.seq_bounded bounded H.word i.castSucc v mem
  obtain ⟨m,pre,post,src,singles,_⟩:=H.max_transition i.isLt lo current data.2
  rw [H.state_agrees i] at pre post
  exact ⟨data.1,Nat.zero_lt_of_lt pos,m,pre,by rw [splaySeq_succ];exact post,src,singles⟩

theorem upper_tail_far {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h k : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (a b : Fin (H.dates+1)) (ab : a≤b) (bk : b.val≤k) (inside : ∀i∈during a b,H.InsideOnly R c i) :
    (∑i∈during a b,if H.word i<(H.row k).key then
      (rowHits H.initial H.word i (H.row k).key (H.upperTail R c (H.row k).key h i.val)).length else 0) ≤
      3*H.atomSize (H.forkNames R) c+7*H.atomDates (H.forkNames R) (H.rowsOf R) c+H.atomPartners (H.forkNames R) (H.rowsOf R) c := by
  let z := (H.row k).key
  let U := fun t : Fin (H.dates+1)=>H.upperTail R c z h t.val
  let A := during a b
  have time (i : Fin H.dates) (im : i∈A) : i.val<k := (during_mem.1 im).2.trans_le bk
  have hit (i : Fin H.dates) (im : i∈A) (y : Nat) (ym : y∈rowHits H.initial H.word i z (U i.castSucc)) :
      i.val∈H.rowsOf R ∧ H.Alive R c i.val y := by
    obtain ⟨vis,live,_⟩ := (H.right_tail_hit closed kept span km i (time i im).le).1 ym
    exact ⟨H.retained_touch closed live vis,live⟩
  let N := H.initial.toKeyList.sum+z
  have bounded (x : Nat) (xm : x∈H.initial) : x≤N :=
    (List.single_le_sum (fun j _=>Nat.zero_le j) x (mem_iff_mem_toKeyList.1 xm)).trans (Nat.le_add_right _ _)
  have actual := Arm.proper_left_visits N H.word H.initialBST H.all_present H.enumerates H.avoids231 H.word_injective bounded
    (by dsimp [N];omega : z≤N) U a b ab
    (fun i im=>(H.center_live closed kept span km (time i im).le).2)
    (fun i im ext y ym=>H.visit_futures i (hit i im y ym).2 (by
      have low : z≤y := ((H.right_tail_hit closed kept span km i (time i im).le).1 ym).2.2
      omega))
    (fun i im=>H.tail_high_quiet closed kept span km i (time i im) (inside i im))
    (fun i im=>H.tail_max_stable closed kept span km i (time i im))
    (fun i im lo hi=>by
      obtain ⟨nxt,pos,m,pre,post,_,_⟩ := H.upper_tail_match closed kept span km bounded i (time i im) lo hi
      exact ⟨nxt,pos,m,pre,post⟩)
  let pos := fun i : Fin H.dates=>positive H.initial H.word i z (U i.castSucc)
  let fee := fun i : Fin H.dates=>(receiptKeys H.initial H.word i z (U i.castSucc)).card
  have charges (i : Fin H.dates) (_ : i∈A) : (if H.word i<z then 7*pos i+fee i else if H.word i≤U i.castSucc then 5 else 0)≤7*pos i+fee i := by
    by_cases ext : H.word i<z
    · simp [ext]
    by_cases hi : H.word i≤U i.castSucc
    · have contact : H.word i∈rowHits H.initial H.word i z (U i.castSucc) := by
        rw [H.row_hits_native,List.mem_filter]
        exact ⟨H.self_visits i,decide_eq_true ⟨Nat.le_of_not_gt ext,hi⟩⟩
      have nonempty : rowHits H.initial H.word i z (U i.castSucc)≠[] := fun eq=>List.not_mem_nil (eq ▸ contact)
      have single : pos i=1 := ite_eq_right nonempty
      simp [ext,hi,single];omega
    · simp [ext,hi]
  have sum := sum_le_sum charges
  rw [sum_add_distrib,←Finset.mul_sum] at sum
  have visits := H.interval_positive_sum A R c (fun _=>z) _ hit
  have fees := H.interval_receipt_sum A (H.forkNames R) (H.rowsOf R) c (fun _=>z) _
    (fun i im y ym=>⟨(hit i im y ym).1,(hit i im y ym).2.1⟩)
  have pop := H.tail_population span km a.val
  calc
    _ ≤ _ := actual
    _ ≤ 3*H.atomSize (H.forkNames R) c+(7*(∑i∈A,pos i)+∑i∈A,fee i) :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 pop) sum
    _ ≤ _ := by
      rw [←Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 7 visits) _) fees

theorem true_high_tail {C : Nat} (primitive : ArmWord.Summable C) {R : Finset Nat}
    (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty) {c l h k : Nat}
    (span : H.AtomInterval (H.forkNames R) c l h) (km : k∈H.atomOwners R c)
    (a b : Fin (H.dates+1)) (ab : a≤b) (bk : b.val≤k) (inside : ∀i∈during a b,H.InsideOnly R c i) :
    (∑i∈during a b,(rowHits H.initial H.word i (H.row k).key (H.upperTail R c (H.row k).key h i.val)).length) ≤
      (32*C+1)*H.properBudget R c := by
  let z := (H.row k).key
  let U := fun t : Fin (H.dates+1)=>H.upperTail R c z h t.val
  let A := during a b
  let work := fun i=>(rowHits H.initial H.word i z (U i.castSucc)).length
  let far := fun i=>if H.word i<z then work i else 0
  let tax := fun i : Fin H.dates=>if i.val∈H.atomOwners R c then H.ownTax R i.val else 0
  have time (i : Fin H.dates) (im : i∈A) : i.val<k := (during_mem.1 im).2.trans_le bk
  let N:=H.initial.toKeyList.sum+h+z
  have bounded (x : Nat) (xm : x∈H.initial) : x≤N := by
    have h0 : x≤H.initial.toKeyList.sum := List.single_le_sum (fun j _=>Nat.zero_le j) x (mem_iff_mem_toKeyList.1 xm)
    dsimp [N];omega
  have cap (i : Fin (H.dates+1)) : U i≤N := (H.upper_tail_le R c z h i.val).trans (by dsimp [N];omega)
  have legit := ArmWord.actual_max_block primitive H.initial H.word H.initialBST H.all_present bounded U z
    (fun i=>H.ownTax R i.val) (by dsimp [N];omega) cap a b ab
    (fun i im=>H.tail_max_stable closed kept span km i (time i im))
    (fun i im=>H.tail_high_quiet closed kept span km i (time i im) (inside i im))
    (fun i im=>H.upper_tail_match closed kept span km bounded i (time i im))
  let charges := fun i=>if H.word i<z then work i else if H.word i ≤ U i.castSucc then H.ownTax R i.val else 0
  have split (i : Fin H.dates) (im : i∈A) : charges i ≤ far i+tax i := by
    by_cases ext : H.word i<z
    · simp [charges,far,ext]
    by_cases low : H.word i ≤ U i.castSucc
    · have own := ((H.tail_max_iff closed kept span km i (time i im)).2 ⟨Nat.le_of_not_gt ext,low⟩).1
      simp [charges,far,tax,low,own,ext]
    · simp [charges,far,low,ext]
  have fee := sum_le_sum split
  rw [sum_add_distrib] at fee
  have farCap := H.upper_tail_far closed kept span km a b ab bk inside
  have ownCap := H.own_tax_sum A R c
  have initial := H.tail_population span km a.val
  apply legit.trans (Nat.mul_le_mul_left _ ?_)
  change (H.initial.toKeyList.filter (inRange z (U a))).length+(∑i∈A,charges i)≤_
  change (H.initial.toKeyList.filter (inRange z (U a))).length≤H.atomSize _ c at initial
  change (∑i∈A,far i)≤_ at farCap
  change (∑i∈A,tax i)≤_ at ownCap
  dsimp only [properBudget]
  omega

#print axioms true_high_tail
end
end SplayLaminar.Preorder.Execution
