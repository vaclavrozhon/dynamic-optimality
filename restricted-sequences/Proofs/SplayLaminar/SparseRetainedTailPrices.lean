import SplayLaminar.SparseRetainedTail

/-! The two terminal arms use the same pending original query as their
common endpoint, even when unrequested dictionary keys lie on both sides. -/
namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (E:PartialExecution)

theorem mask_tail_colors_at_rate (pos:0<E.dates) {R:Finset Nat} (closed:E.skeleton.Closed R)
    (kept:(E.skeleton.rowsOf R).Nonempty) {c l h:Nat} {k:Fin E.dates}
    (span:Retained.Span E R c l h) (last:k.val∈E.skeleton.atomOwners R c)
    (a b:Fin (E.dates+1)) (ab:a≤b) (bk:b.val≤k.val) (inside:∀i∈during a b,Retained.Inside E pos R c i)
    (f:Nat→Nat) (mono:Monotone f) (W:Finset (Fin E.dates)) (AW:during a b⊆W)
    (marked:E.maskSingle R W f) (rates:Execution.ColorRates) :
    rates.den*(∑i∈during a b,E.maskSites R c f i)≤2*(rates.factor*E.maskBudget R c f W rates) := by
  let z:=E.word k
  let floor:=fun i:Fin (E.dates+1)=>E.skeleton.lowerTail R c z l i.val
  let top:=fun i:Fin (E.dates+1)=>E.skeleton.upperTail R c z h i.val
  have time (i:Fin E.dates) (im:i∈during a b) : i<k := (during_mem.1 im).2.trans_le bk
  have zz:l≤z ∧ z≤h:=(span.2 z (E.present k)).2 (mem_filter.1 last).2
  let L:=fun i:Fin E.dates=>rowHits E.initial E.word i (floor i.castSucc) z
  let U:=fun i:Fin E.dates=>rowHits E.initial E.word i z (top i.castSucc)
  have lower (i:Fin E.dates) (im:i∈during a b) (y:Nat): y∈L i↔y∈E.maskNames R c i ∧ y≤z:=
    Retained.tail_lo_names E pos closed kept span last (time i im).le
  have upper (i:Fin E.dates) (im:i∈during a b) (y:Nat): y∈U i↔y∈E.maskNames R c i ∧ z≤y:=
    Retained.tail_hi_names E pos closed kept span last (time i im).le
  have own (i:Fin E.dates) (im:i∈during a b) {y:Nat} (mem:y∈E.maskNames R c i) :
      floor i.castSucc≤E.word i ∧ E.word i≤top i.castSucc:=by
    obtain ⟨hit,live⟩:=(E.mask_mem pos closed).1 mem
    exact (Retained.current_at_tail E pos closed kept span last (time i im).le).1
      (mem_filter.2 ⟨Retained.retained_row E pos closed live hit,inside i im y hit live⟩)
  have lowOwn (i:Fin E.dates) (im:i∈during a b):
      (i.val∈E.skeleton.atomOwners R c ∧ E.word i<z) ↔ floor i.castSucc≤E.word i ∧ E.word i≤z :=
    Retained.tail_lo_iff E pos closed kept span last (time i im)
  have highOwn (i:Fin E.dates) (im:i∈during a b):
      (i.val∈E.skeleton.atomOwners R c ∧ z<E.word i) ↔ z≤E.word i ∧ E.word i≤top i.castSucc :=
    Retained.tail_hi_iff E pos closed kept span last (time i im)
  have P:Proper E.initial E.word floor z a b:=by
    refine ⟨E.initialBST,E.present,E.skeleton.word_injective,ab,fun i im=>(Retained.centered E pos closed kept span last (time i im).le).1,?_,?_,?_,?_⟩
    · intro i im small
      exact List.eq_nil_iff_forall_not_mem.2 (fun y seen=>small.not_ge (own i im (((lower i im y).1 seen).1)).1)
    · intro i im outside
      apply (E.skeleton.lower_tail_succ ..).trans (ite_eq_right ?_)
      intro cond
      have bounds:=(lowOwn i im).1 cond
      omega
    · intro i im low high
      exact (E.skeleton.lower_tail_succ ..).trans ((ite_eq_left ((lowOwn i im).2 ⟨low,high⟩)).trans (max_eq_right (low.trans (Nat.le_succ _))))
    · exact fun i im _ y ym=>E.mask_active (((lower i im y).1 ym).1)
  have payL:=E.mask_min_price span P (E.skeleton.tail_lower_increases ..) zz.2 f mono W AW marked
    (fun i im low high=>(mem_filter.1 ((lowOwn i im).2 ⟨low,high⟩).1).1) (fun i im y ym=>((lower i im y).1 ym).1) rates
  have payU:=E.mask_max_price (top:=top) span ab zz.1 zz.2 (fun i=>E.skeleton.tail_upper_decreases ..)
    (fun i im=>(Retained.centered E pos closed kept span last (time i im).le).2)
    (fun i im large=>List.eq_nil_iff_forall_not_mem.2 (fun y seen=>large.not_ge (own i im (((upper i im y).1 seen).1)).2))
    (fun i im outside=>(E.skeleton.upper_tail_succ ..).trans (ite_eq_right (fun cond=>by have bounds:=(highOwn i im).1 cond;omega)))
    (fun i im low high=>by
      have yes:=(highOwn i im).2 ⟨low,high⟩
      exact ⟨(E.skeleton.upper_tail_succ ..).trans ((ite_eq_left yes).trans (min_eq_right ((Nat.sub_le ..).trans high))),Nat.zero_lt_of_lt yes.2⟩)
    f mono W AW marked (fun i im low high=>(mem_filter.1 ((highOwn i im).2 ⟨low,high⟩).1).1)
    (fun i im y ym=>((upper i im y).1 ym).1) rates
  have each (i:Fin E.dates) (im:i∈during a b) : E.maskSites R c f i≤(colors f (L i)).card+(colors f (U i)).card:=by
    apply (card_le_card (t:=colors f (L i)∪colors f (U i)) ?_).trans (card_union_le ..)
    intro u um
    obtain ⟨y,ym,eq⟩:=mem_image.1 um
    rcases le_total y z with low|high
    · exact mem_union_left _ (mem_image.2 ⟨y,List.mem_toFinset.2 ((lower i im y).2 ⟨ym,low⟩),eq⟩)
    · exact mem_union_right _ (mem_image.2 ⟨y,List.mem_toFinset.2 ((upper i im y).2 ⟨ym,high⟩),eq⟩)
  have invoice:=Nat.mul_le_mul_left rates.den (sum_le_sum each)
  rw [sum_add_distrib,Nat.mul_add] at invoice
  change rates.den*(∑i∈during a b,(colors f (L i)).card)≤_ at payL
  change rates.den*(∑i∈during a b,(colors f (U i)).card)≤_ at payU
  omega

#print axioms mask_tail_colors_at_rate
end
end SplayLaminar.Preorder.PartialExecution
