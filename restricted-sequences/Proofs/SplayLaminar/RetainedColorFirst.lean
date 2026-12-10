import SplayLaminar.RetainedColorTail

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open SplayLaminar.Packet
noncomputable section
variable (H:Execution)

private theorem virgin_invoice (t q p v g:Nat) (pos:1≤t) :
    t*(15*q+2*p)+4*v+4*t*g*(1+Nat.clog 2 t)≤16*(t^4*(g+1)+t^2*(q+p+1)+v) := by
  have exp:t≤2^t:=Nat.le_of_lt Nat.lt_two_pow_self
  have lg:=Nat.clog_le_of_le_pow exp
  have tt:t≤t^2:=by nlinarith
  have t4:t^2≤t^4:=Nat.pow_le_pow_right pos (by decide)
  have g4:=Nat.mul_le_mul_right g t4
  have cg:=Nat.mul_le_mul_left (4*t*g) (show 1+Nat.clog 2 t≤2*t by omega)
  have qs:=Nat.mul_le_mul_right q tt
  have ps:=Nat.mul_le_mul_right p tt
  nlinarith only [g4,cg,qs,ps,Nat.zero_le (t^2*q),Nat.zero_le (t^2*p),Nat.zero_le v,Nat.zero_le (t^4*g),Nat.zero_le (t^4),Nat.zero_le (t^2)]

theorem retained_first_colors {R:Finset Nat} (closed:H.Closed R) (kept:(H.rowsOf R).Nonempty) {c l h:Nat}
    (span:H.AtomInterval (H.forkNames R) c l h) (a b:Fin (H.dates+1)) (ab:a≤b)
    (first:∀u∈H.atomOwners R c,b.val≤u) (f:Nat→Nat) (mono:Monotone f)
    (W:Finset (Fin H.dates)) (AW:during a b⊆W) (t:Nat) (pos:1≤t) :
    t*(∑i∈during a b,H.fineSites R c f i)≤16*H.colorBudget R c f W t := by
  let A:=during a b
  let G:=H.originalAtom R c
  have names (i:Fin H.dates) (im:i∈A) (y:Nat) : y∈rowHits H.initial H.word i l h ↔ y∈H.coarseNames R c i :=by
    rw [H.coarse_mem closed]
    refine ⟨fun hit=>⟨((H.range_hit span i y).1 hit).1,(H.first_live_support closed kept span i ?_ hit).2⟩,
      fun ⟨hit,alive⟩=>(H.range_hit span i y).2 ⟨hit,alive.1⟩⟩
    exact fun u um=>(during_mem.1 im).2.le.trans (first u um)
  have raw:=color_span H.word H.initialBST H.all_present H.enumerates H.avoids231 H.word_injective span.1 a b ab
    (fun i ib=>H.virgin_before closed kept span i (fun u um=>ib.trans_le (first u um))) f mono t pos
  have sampled:footprint H.initial H.word a b l h⊆G:=by
    intro y ym
    obtain ⟨i,im,hit⟩:=mem_biUnion.1 ym
    exact H.coarse_inside closed ((names i im y).1 (List.mem_toFinset.1 hit))
  have palette:=card_le_card (image_subset_image (f:=f) sampled)
  obtain ⟨q,_,v⟩:=H.colored_inputs (fun _=>l) (fun _=>h) A W AW (fun i im y ym=>(names i im y).1 ym)
  have p: (∑i∈A,(receiptKeys H.initial H.word i l h).card)≤∑i∈W,H.partnersAt R c i:=
    (sum_le_sum (fun i im=>H.receipts_le i l h (H.coarseNames R c i) (fun y ym=>(names i im y).1 ym))).trans (sum_le_sum_of_subset AW)
  have money:=virgin_invoice t (∑i∈W,H.rich R c i) (∑i∈W,H.partnersAt R c i) (∑i∈W,(H.coarseNames R c i).card) (G.image f).card pos
  rw [sum_congr rfl (fun i im=>H.inner_color_eq f i _ _ (names i im))] at raw
  apply raw.trans (le_trans ?_ money)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left t (Nat.add_le_add (Nat.mul_le_mul_left 15 q) (Nat.mul_le_mul_left 2 p)))
    (Nat.mul_le_mul_left 4 v)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4*t) palette))

#print axioms retained_first_colors
end
end SplayLaminar.Preorder.Execution
