import SplayLaminar.SparseRetainedCut
import SplayLaminar.SparseRetainedBudget

/-! The extremal retained phase is an ordinary proper phase of the original
sparse word, with exactly its physical retained contacts on every row. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open SplayLaminar.Packet
noncomputable section
variable (E : PartialExecution) (pos : 0<E.dates)

theorem prior_live {R:Finset Nat} {c t u y:Nat} (tu:t≤u) (live:Live E pos R c u y) :
    Live E pos R c t y := by
  obtain ⟨col,v,vm,clock,owns⟩:=live
  exact ⟨col,v,vm,tu.trans clock,owns⟩

theorem live_own_iff {R:Finset Nat} (closed:E.skeleton.Closed R) {c:Nat} (i:Fin E.dates) :
    Live E pos R c i.val (E.word i) ↔ i.val∈E.skeleton.atomOwners R c := by
  constructor
  · intro live
    have hit:E.word i∈RealPath E i:=by
      change E.word i ∈ SplayTraversal.Physical.visited (splaySeq E.initial E.word i.castSucc) (E.word i)
      simp [visited_native (seq_bst E.initialBST E.word i.castSucc) (seq_member (E.present i) E.word i.castSucc)]
    exact mem_filter.2 ⟨retained_row E pos closed live hit,color_at E pos live⟩
  · exact source_live E pos

theorem right_packet {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c l h s:Nat} {u:Fin E.dates} (span:Span E R c l h) (endpt:RightWitness E pos R c u)
    (start:s∈E.skeleton.atomOwners R c) (a b:Fin (E.dates+1)) (ab:a≤b) (sa:s≤a.val) (bu:b.val≤u.val+1) :
    let floor:=fun t:Fin (E.dates+1)=>E.skeleton.risingCut R c l t.val
    Proper E.initial E.word floor h a b ∧
    (∀i∈during a b,∀y,y∈rowHits E.initial E.word i (floor i.castSucc) h ↔ y∈E.maskNames R c i) ∧
    (∀i∈during a b,i.val∈E.skeleton.atomOwners R c ↔ floor i.castSucc≤E.word i ∧ E.word i≤h) := by
  let floor:=fun t:Fin (E.dates+1)=>E.skeleton.risingCut R c l t.val
  have time (i:Fin E.dates) (im:i∈during a b) : i.val≤u.val:=by have h:=(during_mem.1 im).2;omega
  have right:=fun (s:Nat) (lt:s<u.val+1) (own:s∈E.skeleton.atomOwners R c)=>
    next_right E pos closed endpt own (Nat.lt_succ_iff.1 lt)
  have name (i:Fin E.dates) (im:i∈during a b) (y:Nat) : y∈rowHits E.initial E.word i (floor i.castSucc) h ↔ y∈E.maskNames R c i :=
    (rising_hit E pos closed keep span right (Nat.le_succ_of_le (time i im))).trans (E.mask_mem pos closed).symm
  have ord (i:Fin E.dates) (im:i∈during a b) : i.val∈E.skeleton.atomOwners R c ↔ floor i.castSucc≤E.word i ∧ E.word i≤h :=
    (live_own_iff E pos closed i).symm.trans (rising_live E pos closed keep span right (Nat.le_succ_of_le (time i im)) (E.present i))
  refine ⟨⟨E.initialBST,E.present,E.skeleton.word_injective,ab,?_,?_,?_,?_,?_⟩,name,ord⟩
  · intro i im
    obtain ⟨y,live,hit⟩:=endpt.2
    have range:=(rising_live E pos closed keep span right (Nat.le_succ_of_le (time i im)) (E.on_initial hit)).1
      (prior_live E pos (time i im) live)
    exact range.1.trans range.2
  · intro i im lower
    apply List.eq_nil_iff_forall_not_mem.2
    intro y ym
    obtain ⟨hit,live⟩:=(E.mask_mem pos closed).1 ((name i im y).1 ym)
    have lim:=((rising_live E pos closed keep span right (Nat.le_succ_of_le (time i im)) (E.on_initial hit)).1 live).1
    have no:i.val∉E.skeleton.atomOwners R c:=fun own=>lower.not_ge ((ord i im).1 own).1
    have si0:=sa.trans (during_mem.1 im).1
    have si:s < i.val:=lt_of_le_of_ne si0 (fun eq=>no (eq ▸ start))
    have up:=follows_right E pos closed endpt start (si0.trans (time i im)) si live hit
    exact no (mem_filter.2 ⟨retained_row E pos closed live hit,le_antisymm
      ((color_mono _ (lower.le.trans lim)).trans_eq (color_at E pos live)) up⟩)
  · intro i im outside
    have no:i.val∉E.skeleton.atomOwners R c:=fun own=>by
      rcases outside with lt|gt
      · exact lt.not_ge ((ord i im).1 own).1
      · exact gt.not_ge ((ord i im).1 own).2
    exact (E.skeleton.rising_succ ..).trans (ite_eq_right no)
  · intro i im lo hi
    exact (E.skeleton.rising_succ ..).trans ((ite_eq_left ((ord i im).2 ⟨lo,hi⟩)).trans (max_eq_right (lo.trans (Nat.le_succ _))))
  · exact fun i im _ y ym=>E.mask_active ((name i im y).1 ym)

theorem left_packet {R:Finset Nat} (closed:E.skeleton.Closed R) (keep:(E.skeleton.rowsOf R).Nonempty)
    {c l h s:Nat} {u:Fin E.dates} (span:Span E R c l h) (endpt:LeftWitness E pos R c u)
    (start:s∈E.skeleton.atomOwners R c) (a b:Fin (E.dates+1)) (ab:a≤b) (sa:s≤a.val) (bu:b.val≤u.val+1) :
    let top:=fun t:Fin (E.dates+1)=>E.skeleton.fallingCut R c h t.val
    (∀i∈during a b,l≤top i.castSucc) ∧
    (∀i∈during a b,top i.castSucc<E.word i → rowHits E.initial E.word i l (top i.castSucc)=[]) ∧
    (∀i∈during a b,(E.word i<l ∨ top i.castSucc<E.word i)→top i.succ=top i.castSucc) ∧
    (∀i∈during a b,l≤E.word i→E.word i≤top i.castSucc→top i.succ=E.word i-1 ∧ 0<E.word i) ∧
    (∀i∈during a b,∀y,y∈rowHits E.initial E.word i l (top i.castSucc) ↔ y∈E.maskNames R c i) ∧
    (∀i∈during a b,i.val∈E.skeleton.atomOwners R c ↔ l≤E.word i ∧ E.word i≤top i.castSucc) := by
  let top:=fun t:Fin (E.dates+1)=>E.skeleton.fallingCut R c h t.val
  have time (i:Fin E.dates) (im:i∈during a b) : i.val≤u.val:=by have clock:=(during_mem.1 im).2;omega
  have left:=fun (s:Nat) (lt:s<u.val+1) (own:s∈E.skeleton.atomOwners R c)=>
    next_left E pos closed endpt own (Nat.lt_succ_iff.1 lt)
  have name (i:Fin E.dates) (im:i∈during a b) (y:Nat) : y∈rowHits E.initial E.word i l (top i.castSucc) ↔ y∈E.maskNames R c i :=
    (falling_hit E pos closed keep span left (Nat.le_succ_of_le (time i im))).trans (E.mask_mem pos closed).symm
  have ord (i:Fin E.dates) (im:i∈during a b) : i.val∈E.skeleton.atomOwners R c ↔ l≤E.word i ∧ E.word i≤top i.castSucc :=
    (live_own_iff E pos closed i).symm.trans (falling_live E pos closed keep span left (Nat.le_succ_of_le (time i im)) (E.present i))
  refine ⟨?_,?_,?_,?_,name,ord⟩
  · intro i im
    obtain ⟨y,live,hit⟩:=endpt.2
    have range:=(falling_live E pos closed keep span left (Nat.le_succ_of_le (time i im)) (E.on_initial hit)).1
      (prior_live E pos (time i im) live)
    exact range.1.trans range.2
  · intro i im upper
    apply List.eq_nil_iff_forall_not_mem.2
    intro y ym
    obtain ⟨hit,live⟩:=(E.mask_mem pos closed).1 ((name i im y).1 ym)
    have lim:=((falling_live E pos closed keep span left (Nat.le_succ_of_le (time i im)) (E.on_initial hit)).1 live).2
    have no:i.val∉E.skeleton.atomOwners R c:=fun own=>upper.not_ge ((ord i im).1 own).2
    have si0:=sa.trans (during_mem.1 im).1
    have si:s < i.val:=lt_of_le_of_ne si0 (fun eq=>no (eq ▸ start))
    have down:=follows_left E pos closed endpt start (si0.trans (time i im)) si live hit
    exact no (mem_filter.2 ⟨retained_row E pos closed live hit,le_antisymm down
      ((color_at E pos live) ▸ color_mono (E.skeleton.forkNames R) (lim.trans upper.le))⟩)
  · intro i im outside
    have no:i.val∉E.skeleton.atomOwners R c:=fun own=>by
      rcases outside with lt|gt
      · exact lt.not_ge ((ord i im).1 own).1
      · exact gt.not_ge ((ord i im).1 own).2
    exact (E.skeleton.falling_succ ..).trans (ite_eq_right no)
  · intro i im lo hi
    have own:=(ord i im).2 ⟨lo,hi⟩
    obtain ⟨⟨z,_,zm⟩,_⟩:=next_left E pos closed endpt own (time i im)
    have key:z∈(E.skeleton.row i.val).tree:=mem_node_iff.2 (.inr (.inl zm))
    have zl:=((E.skeleton.source_side i.isLt key).1).2 zm
    exact ⟨(E.skeleton.falling_succ ..).trans ((ite_eq_left own).trans (min_eq_right ((Nat.sub_le _ _).trans hi))),
      (Nat.zero_le z).trans_lt zl⟩

#print axioms right_packet
#print axioms left_packet
end
end SplayLaminar.Preorder.PartialExecution.Retained
