import SplayLaminar.LeftCut
import SplayLaminar.LeftProper

/-! The decreasing endpoint estimate in the original search dictionary. -/
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay.Relaxed
noncomputable section
variable (H : Execution)

theorem left_cut_active {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u t : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.LeftWitness R c u)
    (tu : t≤u) : l≤H.fallingCut R c h t := by
  obtain ⟨z,live,touch⟩ := endpt.target
  have valid := mem_range.1 (mem_filter.1 (H.retained_touch closed live touch)).1
  have bounds := (H.falling_live closed kept span endpt (tu.trans (Nat.le_succ _)) (H.on_input valid touch)).1 (H.alive_earlier tu live)
  exact bounds.1.trans bounds.2

theorem left_own_iff {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.LeftWitness R c u)
    (i : Fin H.dates) (iu : i.val≤u) :
    i.val∈H.atomOwners R c ↔ l≤H.word i ∧ H.word i≤H.fallingCut R c h i.val := by
  constructor
  · exact H.own_at_upper closed kept span endpt iu
  · intro range
    have live := (H.falling_live closed kept span endpt (iu.trans (Nat.le_succ _))
      (request_in (H.row_mem i.isLt))).2 range
    have touch : H.word i∈(H.atDate i.val).hits := by
      rw [H.frame_shape i.isLt];exact List.mem_append_right _ List.mem_cons_self
    exact mem_filter.2 ⟨H.retained_touch closed live touch,live.1⟩

theorem upper_population_mono (xs : List Nat) {l u h : Nat} (uh : u≤h) :
    (xs.filter (inRange l u)).length≤(xs.filter (inRange l h)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ua : a≤u <;> by_cases la : l≤a <;> by_cases ah : a≤h <;>
      simp [List.filter_cons,inRange,ua,la,ah] <;> omega

private theorem member_le_sum {x : Nat} (xs : List Nat) (mem : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with eq|ins
    · simp [eq]
    · have := ih ins; simp; omega

theorem left_phase {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u s : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.LeftWitness R c u)
    (start : s∈H.atomOwners R c) (a b : Fin (H.dates+1)) (ab : a≤b) (sa : s≤a.val) (bu : b.val≤u+1) :
    (∑i∈during a b,if H.word i<l then (rowHits H.initial H.word i l (H.fallingCut R c h i.val)).length else 0) ≤
      3*H.atomSize (H.forkNames R) c + 7*H.atomDates (H.forkNames R) (H.rowsOf R) c +
        H.atomPartners (H.forkNames R) (H.rowsOf R) c := by
  let cut := fun t : Fin (H.dates+1)=>H.fallingCut R c h t.val
  let A := during a b
  have time (i : Fin H.dates) (im : i∈A) : i.val≤u := Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have hit (i : Fin H.dates) (im : i∈A) (y : Nat) (ym : y∈rowHits H.initial H.word i l (cut i.castSucc)) :
      i.val∈H.rowsOf R ∧ H.Alive R c i.val y := by
    obtain ⟨vis,live⟩ := (H.left_range_hit closed kept span endpt i (time i im)).1 ym
    exact ⟨H.retained_touch closed live vis,live⟩
  have iffOwn (i : Fin H.dates) (im : i∈A) :
      i.val∈H.atomOwners R c ↔ l≤H.word i ∧ H.word i≤cut i.castSucc := H.left_own_iff closed kept span endpt i (time i im)
  have move (i : Fin H.dates) : cut i.succ=(if i.val∈H.atomOwners R c then min (cut i.castSucc) (H.word i-1) else cut i.castSucc) :=
    H.falling_succ .. 
  let N := H.initial.toKeyList.sum+l
  have bounded (k : Nat) (h : k∈H.initial) : k≤N := by
    exact (member_le_sum _ (mem_iff_mem_toKeyList.1 h)).trans (Nat.le_add_right _ _)
  have actual := Arm.proper_left_visits N H.word H.initialBST H.all_present H.enumerates H.avoids231 H.word_injective bounded (by dsimp [N];omega) cut a b ab
    (fun i im=>H.left_cut_active closed kept span endpt (time i im))
    (fun i im beyond y ym=>H.visit_futures i (hit i im y ym).2 (by
      intro eq
      have bound := ((H.falling_live closed kept span endpt ((time i im).trans (Nat.le_succ _))
        (H.on_input i.isLt ((H.left_range_hit closed kept span endpt i (time i im)).1 ym).1)).1 (hit i im y ym).2).1
      omega))
    (fun i im=>H.proper_outside_right closed kept span endpt start i (sa.trans (during_mem.1 im).1) (time i im))
    (fun i im out=>by
      rw [move,ite_eq_right]
      intro own
      obtain ⟨a,b⟩ := (iffOwn i im).1 own
      omega)
    (fun i im valid pos=>by
      have own := (iffOwn i im).2 ⟨valid,pos⟩
      rw [move,ite_eq_left own,min_eq_right (by omega : H.word i-1 ≤ cut i.castSucc)]
      obtain ⟨⟨z,_,left⟩,right⟩ := H.next_left closed endpt own (time i im)
      have ordered := subtree_ordered (request_branch (H.row_mem i.isLt)) H.inputBST
      have sourcePos := lt_of_IsBST_left _ _ _ ordered left
      have current (k : Nat) (member : k∈(H.atDate i.val).state) : k≤N := by
        rw [H.state_agrees i] at member
        exact Arm.seq_bounded bounded H.word i.castSucc k member
      obtain ⟨m,pre,post,_,_,_⟩ := H.max_transition i.isLt valid current right
      rw [H.state_agrees i] at pre post
      exact ⟨rfl,Nat.lt_of_le_of_lt (Nat.zero_le z) sourcePos,m,pre,by rw [splaySeq_succ];exact post⟩)
  let pos := fun i : Fin H.dates=>positive H.initial H.word i l (cut i.castSucc)
  let fee := fun i : Fin H.dates=>(receiptKeys H.initial H.word i l (cut i.castSucc)).card
  have charges (i : Fin H.dates) (im : i∈A) : (if H.word i<l then 7*pos i+fee i else if H.word i≤cut i.castSucc then 5 else 0)≤7*pos i+fee i := by
    by_cases right : H.word i<l
    · simp [right]
    by_cases lower : H.word i≤cut i.castSucc
    · have self : H.word i∈(H.atDate i.val).hits := by rw [H.frame_shape i.isLt];exact List.mem_append_right _ List.mem_cons_self
      have own := (iffOwn i im).2 ⟨Nat.le_of_not_gt right,lower⟩
      have ownLive : H.Alive R c i.val (H.word i) :=
        ⟨(mem_filter.1 own).2,i.val,(mem_filter.1 own).1,le_rfl,(mem_filter.1 (mem_filter.1 own).1).2,.inl rfl⟩
      have contact := (H.left_range_hit closed kept span endpt i (time i im)).2 ⟨self,ownLive⟩
      have nonempty : rowHits H.initial H.word i l (cut i.castSucc)≠[] := fun eq=>List.not_mem_nil (eq ▸ contact)
      have single : pos i=1 := ite_eq_right nonempty
      simp [right,lower,single];omega
    · simp [right,lower]
  have sum := sum_le_sum charges
  rw [sum_add_distrib,←Finset.mul_sum] at sum
  have visits := H.interval_positive_sum A R c (fun _=>l) _ hit
  have fees := H.interval_receipt_sum A (H.forkNames R) (H.rowsOf R) c (fun _=>l) _
    (fun i im y ym=>⟨(hit i im y ym).1,(hit i im y ym).2.1⟩)
  have pop := upper_population_mono H.initial.toKeyList (l:=l) (H.cut_le_high R c h a.val)
  rw [H.interval_mass span] at pop
  calc
    _ ≤ _ := actual
    _ ≤ 3*H.atomSize (H.forkNames R) c+(7*(∑i∈A,pos i)+∑i∈A,fee i) :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 pop) sum
    _ ≤ _ := by
      rw [←Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 7 visits) _) fees

#print axioms left_phase
end
end SplayLaminar.Preorder.Execution
