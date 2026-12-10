import SplayLaminar.RetainedColorRates
import SplayLaminar.RetainedColorFirst

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (H:Execution)
theorem retained_right_colors_at_rate {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h u s:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (endpt:H.RightWitness R c u) (start:s∈H.atomOwners R c)
    (a b:Fin (H.dates+1)) (ab:a≤b) (sa:s≤a.val) (bu:b.val≤u+1)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W) (marked:H.singleOn R W f)
    (rates:ColorRates) : rates.den*(∑i∈during a b,H.fineSites R c f i)≤rates.factor*H.rateBudget R c f W rates := by
  let floor:=fun a:Fin (H.dates+1)=>H.risingCut R c l a.val
  have time (i:Fin H.dates) (im:i∈during a b) : i.val≤u := Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have names (i:Fin H.dates) (im:i∈during a b) (y:Nat) : y∈rowHits H.initial H.word i (floor i.castSucc) h↔y∈H.coarseNames R c i :=
    (H.proper_range_hit closed kept span endpt i (time i im)).trans (H.coarse_mem closed).symm
  have own (i:Fin H.dates) (im:i∈during a b) : i.val∈H.atomOwners R c ↔ floor i.castSucc≤H.word i ∧ H.word i≤h :=H.proper_own_iff closed kept span endpt i (time i im)
  have P:Proper H.initial H.word floor h a b:=by
    refine ⟨H.initialBST,H.all_present,H.word_injective,ab,fun i im=>H.cut_active closed kept span endpt (time i im),?_,?_,?_,?_⟩
    · exact fun i im=>H.proper_outside_left closed kept span endpt start i (sa.trans (during_mem.1 im).1) (time i im)
    · intro i im outside
      have no:i.val∉H.atomOwners R c:=fun yes=>by have h:=(own i im).1 yes;omega
      exact (H.rising_succ ..).trans (ite_eq_right no)
    · intro i im low high
      exact (H.rising_succ ..).trans ((ite_eq_left ((own i im).2 ⟨low,high⟩)).trans (max_eq_right (low.trans (Nat.le_succ _))))
    · exact fun i im _ y ym=>H.coarse_has closed ((names i im y).1 ym)
  have physical:=H.proper_fine_at_rate closed span P (H.base_le_cut ..) le_rfl f mono W AW marked
    (fun i im lx xh=>(mem_filter.1 ((own i im).2 ⟨lx,xh⟩)).1) (fun i im y ym=>(names i im y).1 ym) rates
  rwa [sum_congr rfl (fun i im=>H.inner_color_eq f i _ _ (names i im))] at physical

theorem retained_left_colors_at_rate {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h u s:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (endpt:H.LeftWitness R c u) (start:s∈H.atomOwners R c)
    (a b:Fin (H.dates+1)) (ab:a≤b) (sa:s≤a.val) (bu:b.val≤u+1)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W) (marked:H.singleOn R W f)
    (rates:ColorRates) : rates.den*(∑i∈during a b,H.fineSites R c f i)≤rates.factor*H.rateBudget R c f W rates := by
  let top:=fun a:Fin (H.dates+1)=>H.fallingCut R c h a.val
  have time (i:Fin H.dates) (im:i∈during a b) : i.val≤u := Nat.lt_succ_iff.1 ((during_mem.1 im).2.trans_le bu)
  have names (i:Fin H.dates) (im:i∈during a b) (y:Nat) : y∈rowHits H.initial H.word i l (top i.castSucc)↔y∈H.coarseNames R c i :=
    (H.left_range_hit closed kept span endpt i (time i im)).trans (H.coarse_mem closed).symm
  have own (i:Fin H.dates) (im:i∈during a b) : i.val∈H.atomOwners R c ↔ l≤H.word i ∧ H.word i≤top i.castSucc :=H.left_own_iff closed kept span endpt i (time i im)
  have physical:=H.max_fine_at_rate (top:=top) closed span ab le_rfl span.1 (fun i=>H.cut_le_high ..)
    (fun i im=>H.left_cut_active closed kept span endpt (time i im))
    (fun i im=>H.proper_outside_right closed kept span endpt start i (sa.trans (during_mem.1 im).1) (time i im))
    (fun i im outside=>(H.falling_succ ..).trans (ite_eq_right (fun yes=>by have h:=(own i im).1 yes;omega)))
    (fun i im lx xh=>by
      have yes:=(own i im).2 ⟨lx,xh⟩
      obtain ⟨v,_,vm⟩:=(H.next_left closed endpt yes (time i im)).1
      have lt:v<H.word i:=lt_of_IsBST_left _ _ _ (subtree_ordered (request_branch (H.row_mem i.isLt)) H.inputBST) vm
      exact ⟨(H.falling_succ ..).trans ((ite_eq_left yes).trans (min_eq_right ((Nat.sub_le ..).trans xh))),Nat.zero_lt_of_lt lt⟩)
    f mono W AW marked (fun i im lx xh=>(mem_filter.1 ((own i im).2 ⟨lx,xh⟩)).1) (fun i im y ym=>(names i im y).1 ym) rates
  rwa [sum_congr rfl (fun i im=>H.inner_color_eq f i _ _ (names i im))] at physical

theorem retained_tail_colors_at_rate {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h k:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (km:k∈H.atomOwners R c)
    (a b:Fin (H.dates+1)) (ab:a≤b) (bk:b.val≤k) (inside:∀i∈during a b,H.InsideOnly R c i)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin H.dates)) (AW:during a b⊆W) (marked:H.singleOn R W f)
    (rates:ColorRates) : rates.den*(∑i∈during a b,H.fineSites R c f i)≤2*(rates.factor*H.rateBudget R c f W rates) := by
  let z:=(H.row k).key
  let floor:=fun i:Fin (H.dates+1)=>H.lowerTail R c z l i.val
  let top:=fun i:Fin (H.dates+1)=>H.upperTail R c z h i.val
  have time (i:Fin H.dates) (im:i∈during a b) : i.val<k := (during_mem.1 im).2.trans_le bk
  have z0:=request_in (H.row_mem (mem_range.1 (mem_filter.1 (mem_filter.1 km).1).1))
  have zz:l≤z ∧ z≤h:=(span.2 z z0).2 (mem_filter.1 km).2
  let L:=fun i:Fin H.dates=>rowHits H.initial H.word i (floor i.castSucc) z
  let U:=fun i:Fin H.dates=>rowHits H.initial H.word i z (top i.castSucc)
  have lower (i:Fin H.dates) (im:i∈during a b) (y:Nat): y∈L i↔y∈H.coarseNames R c i ∧ y≤z:=by
    rw [H.coarse_mem closed];exact (H.left_tail_hit closed kept span km i (time i im).le).trans and_assoc.symm
  have upper (i:Fin H.dates) (im:i∈during a b) (y:Nat): y∈U i↔y∈H.coarseNames R c i ∧ z≤y:=by
    rw [H.coarse_mem closed];exact (H.right_tail_hit closed kept span km i (time i im).le).trans and_assoc.symm
  have lowOwn (i:Fin H.dates) (im:i∈during a b) (low:floor i.castSucc≤H.word i) (high:H.word i≤z):=
    ((H.tail_min_iff closed kept span km i (time i im)).2 ⟨low,high⟩).1
  have highOwn (i:Fin H.dates) (im:i∈during a b) (low:z≤H.word i) (high:H.word i≤top i.castSucc):=
    (H.tail_max_iff closed kept span km i (time i im)).2 ⟨low,high⟩
  have P:Proper H.initial H.word floor z a b:=by
    refine ⟨H.initialBST,H.all_present,H.word_injective,ab,fun i im=>(H.center_live closed kept span km (time i im).le).1,?_,?_,?_,?_⟩
    · exact fun i im=>H.tail_low_quiet closed kept span km i (time i im) (inside i im)
    · exact fun i im=>H.tail_min_stable closed kept span km i (time i im)
    · exact fun i im low high=>(H.tail_min_data closed kept span km i (time i im) ⟨low,high⟩).1
    · exact fun i im _ y ym=>H.coarse_has closed (((lower i im y).1 ym).1)
  have payL:=H.proper_fine_at_rate closed span P (H.tail_lower_increases ..) zz.2 f mono W AW marked
    (fun i im low high=>(mem_filter.1 (lowOwn i im low high)).1) (fun i im y ym=>((lower i im y).1 ym).1) rates
  have payU:=H.max_fine_at_rate (top:=top) closed span ab zz.1 zz.2 (fun i=>H.tail_upper_decreases ..)
    (fun i im=>(H.center_live closed kept span km (time i im).le).2) (fun i im=>H.tail_high_quiet closed kept span km i (time i im) (inside i im))
    (fun i im=>H.tail_max_stable closed kept span km i (time i im))
    (fun i im low high=>⟨(H.tail_max_data closed kept span km i (time i im) ⟨low,high⟩).1,
      Nat.zero_lt_of_lt (highOwn i im low high).2⟩)
    f mono W AW marked (fun i im low high=>(mem_filter.1 (highOwn i im low high).1).1)
    (fun i im y ym=>((upper i im y).1 ym).1) rates
  have each (i:Fin H.dates) (im:i∈during a b) : H.fineSites R c f i≤(colors f (L i)).card+(colors f (U i)).card:=by
    apply (card_le_card (t:=colors f (L i)∪colors f (U i)) ?_).trans (card_union_le ..)
    intro a am
    obtain ⟨y,ym,eq⟩:=mem_image.1 am
    rcases le_total y z with low|high
    · exact mem_union_left _ (mem_image.2 ⟨y,List.mem_toFinset.2 ((lower i im y).2 ⟨ym,low⟩),eq⟩)
    · exact mem_union_right _ (mem_image.2 ⟨y,List.mem_toFinset.2 ((upper i im y).2 ⟨ym,high⟩),eq⟩)
  have invoice:=Nat.mul_le_mul_left rates.den (sum_le_sum each)
  rw [sum_add_distrib,Nat.mul_add] at invoice
  change rates.den*(∑i∈during a b,(colors f (L i)).card)≤_ at payL
  change rates.den*(∑i∈during a b,(colors f (U i)).card)≤_ at payU
  omega

theorem retained_first_colors_at_rate {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (a b:Fin (H.dates+1)) (ab:a≤b)
    (first:∀u∈H.atomOwners R c,b.val≤u) (f:Nat→Nat) (mono:Monotone f)
    (W:Finset (Fin H.dates)) (AW:during a b⊆W) (rates:ColorRates) :
    rates.den*(∑i∈during a b,H.fineSites R c f i)≤16*H.rateBudget R c f W rates := by
  let A:=during a b
  let G:=H.originalAtom R c
  have names (i:Fin H.dates) (im:i∈A) (y:Nat) : y∈rowHits H.initial H.word i l h ↔ y∈H.coarseNames R c i :=by
    rw [H.coarse_mem closed]
    refine ⟨fun hit=>⟨((H.range_hit span i y).1 hit).1,(H.first_live_support closed kept span i ?_ hit).2⟩,
      fun ⟨hit,alive⟩=>(H.range_hit span i y).2 ⟨hit,alive.1⟩⟩
    exact fun u um=>(during_mem.1 im).2.le.trans (first u um)
  have raw:=color_span H.word H.initialBST H.all_present H.enumerates H.avoids231 H.word_injective span.1 a b ab
    (fun i ib=>H.virgin_before closed kept span i (fun u um=>ib.trans_le (first u um))) f mono rates.den rates.positive
  have sampled:footprint H.initial H.word a b l h⊆G:=by
    intro y ym
    obtain ⟨i,im,hit⟩:=mem_biUnion.1 ym
    exact H.coarse_inside closed ((names i im y).1 (List.mem_toFinset.1 hit))
  have palette:=card_le_card (image_subset_image (f:=f) sampled)
  obtain ⟨q,_,v⟩:=H.colored_inputs (fun _=>l) (fun _=>h) A W AW (fun i im y ym=>(names i im y).1 ym)
  have p: (∑i∈A,(receiptKeys H.initial H.word i l h).card)≤∑i∈W,H.partnersAt R c i:=
    (sum_le_sum (fun i im=>H.receipts_le i l h (H.coarseNames R c i) (fun y ym=>(names i im y).1 ym))).trans (sum_le_sum_of_subset AW)
  have money:=rates.virgin (∑i∈W,H.rich R c i) (∑i∈W,H.partnersAt R c i) (∑i∈W,(H.coarseNames R c i).card) (G.image f).card
  rw [sum_congr rfl (fun i im=>H.inner_color_eq f i _ _ (names i im))] at raw
  apply raw.trans (le_trans ?_ money)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left rates.den (Nat.add_le_add (Nat.mul_le_mul_left 15 q) (Nat.mul_le_mul_left 2 p)))
    (Nat.mul_le_mul_left 4 v)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4*rates.den) palette))


end
end SplayLaminar.Preorder.Execution
