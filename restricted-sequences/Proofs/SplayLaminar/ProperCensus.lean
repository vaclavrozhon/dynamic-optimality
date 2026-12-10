import SplayLaminar.OwnTariff
import Mathlib.Tactic

namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (H : Execution)

def trueAtomVisits (R : Finset Nat) (c : Nat) (i : Fin H.dates) :=
  if i.val∈H.rowsOf R then ((H.freshNames i.val).filter (fun y=>color (H.forkNames R) y=c)).card else 0

theorem range_census {R : Finset Nat} (closed : H.Closed R) {c lo hi : Nat} (i : Fin H.dates)
    (identified : ∀y,y∈rowHits H.initial H.word i lo hi ↔ y∈(H.atDate i.val).hits ∧ H.Alive R c i.val y) :
    (rowHits H.initial H.word i lo hi).length=H.trueAtomVisits R c i := by
  by_cases yes : i.val∈H.rowsOf R
  · rw [trueAtomVisits,ite_eq_left yes]
    have unique : (rowHits H.initial H.word i lo hi).Nodup := by
      rw [H.row_hits_native]
      exact (SplayLaminar.Preorder.hits_nodup _ (H.native_bst i.isLt) _).filter _
    rw [←List.toFinset_card_of_nodup unique]
    apply congrArg Finset.card
    ext y
    rw [List.mem_toFinset,identified,mem_filter]
    constructor
    · rintro ⟨visit,live⟩
      exact ⟨(H.mem_fresh i.isLt).2 ⟨visit,(H.fresh_iff i.isLt visit).1 (H.live_fresh live)⟩,live.1⟩
    · rintro ⟨fresh,col⟩
      have raw := ((H.mem_fresh i.isLt).1 fresh).1
      exact ⟨raw,(H.current_atom closed yes col raw).2 fresh⟩
  · rw [trueAtomVisits,ite_eq_right yes]
    apply List.length_eq_zero_iff.2 (List.eq_nil_iff_forall_not_mem.2 ?_)
    intro y hit
    obtain ⟨visit,live⟩ := (identified y).1 hit
    exact yes (H.retained_touch closed live visit)

theorem right_owns_source {R : Finset Nat} (closed : H.Closed R) (kept : (H.rowsOf R).Nonempty)
    {c l h u : Nat} (span : H.AtomInterval (H.forkNames R) c l h) (endpt : H.RightWitness R c u)
    (i : Fin H.dates) (iu : i.val ≤ u) (inner : H.risingCut R c l i.val ≤ H.word i ∧ H.word i ≤ h) :
    H.risingCut R c l (i.val+1)=H.word i+1 ∧ ∃m : DequeSplay.Relaxed.NearMatch,
      m.before=DequeSplay.StaticPath.clip (H.word i) h (splaySeq H.initial H.word i.castSucc) ∧
      m.after=DequeSplay.StaticPath.clip (H.word i+1) h (splaySeq H.initial H.word i.succ) ∧
      m.sourceName=H.word i ∧ m.singles ≤ H.ownTax R i.val := by
  have owns := (H.proper_own_iff closed kept span endpt i iu).2 inner
  have near := (H.next_right closed endpt owns iu).2
  obtain ⟨m,pre,post,src,singles,_⟩ := H.min_transition i.isLt inner.2 near
  rw [H.state_agrees i] at pre post
  exact ⟨(H.rising_succ ..).trans ((ite_eq_left owns).trans (max_eq_right (inner.1.trans (Nat.le_succ _)))),
    m,pre,by rw [splaySeq_succ];exact post,src,singles⟩

#print axioms range_census
#print axioms right_owns_source
end
end SplayLaminar.Preorder.Execution
