import Splay.BufferedSites
import Splay.RelaxedCutWeight
import Mathlib.Tactic

/-! Two slab-cell invoices for a real buffered observation. In the first
case the capture was after the cut and the right receipt supplies the
mark. In the second case the cut identifies the owner of the left key. -/
namespace DequeSplay.Relaxed.Trace
open Finset DequeHorizontal SplayAllAge Classical
noncomputable section
variable {κ : Nat} {H : Trace κ}

namespace Buffered

theorem image_budget {ι : Type*} (E : Finset ι) (m : ι→H.Buffered) (J : TimeSlabs)
    (A : Finset Nat) (c k K q : Nat) (gaps : ∀i∈E,(m i).buffer.length≤q)
    (short : ∀i∈E,((m i).visits J).card<k)
    (low : ∀i∈E,(H.farTimes (m i).target).length≤K) (high : ∀i∈E,(m i).donor∈A)
    (width : ∀i∈E,J.index (m i).date<c) :
    (E.image (fun i=>((m i).donor,J.index (m i).date))).card ≤
      2*(2*q+3)^2*((k+1)*((5*chunkCoefficient)*((K+2)*max A.card c)+A.card)) := by
  classical
  let slot:=fun i=>((m i).donor,J.index (m i).date)
  let V:=E.image slot
  have preimage (v : V) : ∃i∈E,slot i=v.val := mem_image.1 v.property
  let sel:=fun v : V=>(preimage v).choose
  have valid (v : V) : sel v∈E:= (preimage v).choose_spec.1
  have same (v : V) : slot (sel v)=v.val:= (preimage v).choose_spec.2
  have bound:=sites_budget (H:=H) (univ : Finset V) (fun v=>m (sel v)) J A c k K q
    (fun v _=>gaps _ (valid v)) (fun v _=>short _ (valid v)) (fun v _=>low _ (valid v))
    (fun v _=>high _ (valid v)) (fun v _=>width _ (valid v)) (by
      intro v _ z _ row col
      apply Subtype.ext
      exact (same v).symm.trans ((Prod.ext row col).trans (same z)))
  simpa only [card_univ,Fintype.card_coe] using bound

end Buffered

def bufferedGroupCoefficient := 54*(5*chunkCoefficient+1)

/-- The two cardinal estimates use only properties local to the sampled
real observations. In particular, the far-target and buffer cutoffs are
imposed only on selected marks. -/
theorem buffered_group {ι : Type} [DecidableEq ι] (G : Finset ι) (A : Finset Nat) (k K q : Nat)
    (pK : 0<K) (l r : ι→H.Receipt) (b : ι→H.Buffered) (age : ι→Nat)
    (owner : ∀o∈G,(l o).donor=(r o).donor)
    (left : ∀o∈G,(b o).donor=(l o).target)
    (right : ∀o∈G,(b o).target=(r o).target)
    (date : ∀o∈G,(b o).date=(r o).date)
    (lag : ∀o∈G,(r o).trueLag<k) (young : ∀o∈G,age o<k)
    (gaps : ∀o∈G,(b o).buffer.length≤q)
    (beginHigh : ∀o∈G,(r o).donor∈A) (midHigh : ∀o∈G,(l o).target∈A)
    (low : ∀o∈G,(H.farTimes (r o).target).length≤K)
    (endAge : ∀o∈G,∀v∈G,r o=r v → age o=age v → o=v)
    (startAge : ∀o∈G,∀v∈G,l o=l v → age o=age v → o=v)
    (seen : ∀o∈G,∀J : TimeSlabs,(l o).acquire≤J.upper (J.index (r o).date) →
      ((b o).visits J).card≤age o) :
    G.card≤bufferedGroupCoefficient*(k+1)^3*(q+2)^2*K*A.card := by
  classical
  rcases G.eq_empty_or_nonempty with rfl|non
  · simp
  obtain ⟨sample,sm⟩:=non
  have ap:0<A.card:=card_pos.2 ⟨_,beginHigh sample sm⟩
  let J:=TimeSlabs.ofCuts A.toList H.n
  let endAt:=fun o=>J.upper (J.index (r o).date)
  let base:=(k+1)*((5*chunkCoefficient)*((K+2)*max A.card (A.card+1))+A.card)
  let L:=G.filter (fun o=>endAt o<(r o).acquire)
  let S:=G.filter (fun o=>(r o).acquire≤endAt o)
  have lm {o} (om : o∈L) : o∈G ∧ endAt o<(r o).acquire:=mem_filter.1 om
  have smem {o} (om : o∈S) : o∈G ∧ (r o).acquire≤endAt o:=mem_filter.1 om
  have cols (o : ι) : J.index (r o).date<A.card+1:=by
    simpa [J] using Nat.lt_succ_of_le (TimeSlabs.within A.toList H.n
      ((r o).tagOnCapture.1.trans ((r o).before.trans (r o).valid)).le)
  have live (o : ι) (om : o∈G) : endAt o≤(l o).donor:=by
    rw [owner o om]
    exact (TimeSlabs.before_upper_cut A.toList H.n (mem_toList.2 (beginHigh o om))
      ((r o).tagOnCapture.1.trans (r o).before)).le
  have held (o : ι) (om : o∈S) : (l o).acquire≤endAt o:=by
    have lt: (l o).target<(r o).target := (left o (smem om).1) ▸ (right o (smem om).1) ▸ (b o).afterDonor
    exact ((l o).capture_order_same_donor (r o) (owner o (smem om).1) lt).le.trans (smem om).2
  have lateBill : L.card≤base*(k*k) := by
    let slot:=fun o=>receiptSlot J (r o)
    apply two_stage_fiber L slot (L.image slot) base (k*k) (fun o om=>mem_image_of_mem _ om)
    · exact Encounter.sites_budget L (fun o=>Encounter.ofReceipt (r o)) J A (A.card+1) k K
        (fun o om=>(Encounter.at_receipt_lag _ J).trans_lt (lag _ (lm om).1))
        (fun o om=>low _ (lm om).1) (fun o om=>beginHigh _ (lm om).1) (fun o _=>cols o)
    · intro site _
      let F:=L.filter (fun o=>slot o=site)
      let E:=F.image r
      have fm {o} (om : o∈F) : o∈L ∧ slot o=site:=mem_filter.1 om
      apply two_stage_fiber F r E k k (fun o om=>mem_image_of_mem _ om)
      · apply post_cut_receipts H.receiptPool E J site k (by simp)
        · intro e em; obtain ⟨o,om,rfl⟩:=mem_image.1 em; exact (fm om).2
        · intro e em; obtain ⟨o,om,rfl⟩:=mem_image.1 em; exact (lm (fm om).1).2
        · intro e em; obtain ⟨o,om,rfl⟩:=mem_image.1 em
          exact (H.macro_le_trueLag J _).trans_lt (lag _ (lm (fm om).1).1)
      · intro e _
        rw [←card_range k]
        apply card_le_card_of_injOn age
        · intro o om
          exact mem_range.2 (young _ (lm (fm (mem_filter.1 om).1).1).1)
        · intro u um v vm ag
          exact endAge _ (lm (fm (mem_filter.1 um).1).1).1 _ (lm (fm (mem_filter.1 vm).1).1).1
            ((mem_filter.1 um).2.trans (mem_filter.1 vm).2.symm) ag
  have storedBill : S.card≤(2*(2*q+3)^2*base)*k := by
    let slot:=fun o=>((b o).donor,J.index (b o).date)
    apply two_stage_fiber S slot (S.image slot) (2*(2*q+3)^2*base) k (fun o om=>mem_image_of_mem _ om)
    · apply Buffered.image_budget
      · exact fun o om=>gaps _ (smem om).1
      · exact fun o om=>(seen o (smem om).1 J (held o om)).trans_lt (young _ (smem om).1)
      · intro o om;rw [right o (smem om).1];exact low _ (smem om).1
      · intro o om;rw [left o (smem om).1];exact midHigh _ (smem om).1
      · intro o om;rw [date o (smem om).1];exact cols o
    · intro site _
      rw [←card_range k]
      apply card_le_card_of_injOn age
      · intro o om;exact mem_range.2 (young _ (smem (mem_filter.1 om).1).1)
      · intro u um v vm ag
        obtain ⟨us,ue⟩:=mem_filter.1 um
        obtain ⟨vs,ve⟩:=mem_filter.1 vm
        have ug:=(smem us).1
        have vg:=(smem vs).1
        obtain ⟨row,col⟩:=Prod.ext_iff.1 (ue.trans ve.symm)
        change (b u).donor=(b v).donor at row
        change J.index (b u).date=J.index (b v).date at col
        rw [left u ug,left v vg] at row
        rw [date u ug,date v vg] at col
        have cut : endAt u=endAt v:=congrArg J.upper col
        have donor := (l u).donor_at_cut (l v) row (held u us) (live u ug)
          (cut ▸ held v vs) (cut ▸ live v vg)
        exact startAge u ug v vg ((l u).same_pair (l v) donor row) ag
  have cover : G⊆L∪S := by
    intro o om
    rcases Nat.lt_or_ge (endAt o) (r o).acquire with late|early
    · exact mem_union_left _ (mem_filter.2 ⟨om,late⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨om,early⟩)
  have factor : (K+2)*max A.card (A.card+1)≤(3*K)*(2*A.card) := by
    rw [Nat.max_eq_right (Nat.le_succ _)]
    exact Nat.mul_le_mul (by omega) (by omega)
  have unit : A.card≤K*A.card:=by simpa using Nat.mul_le_mul_right A.card pK
  let B:=6*(5*chunkCoefficient+1)*K*A.card
  have baseCap:base≤(k+1)*B:=by
    apply Nat.mul_le_mul_left
    dsimp only [B]
    nlinarith only [Nat.mul_le_mul_left (5*chunkCoefficient) factor,unit,Nat.zero_le (K*A.card)]
  have bufCap : (2*q+3)^2≤4*(q+2)^2:=by nlinarith only [Nat.zero_le q]
  have coeff : k*k+2*(2*q+3)^2*k≤9*(q+2)^2*(k+1)^2:=by
    have h:=Nat.mul_le_mul_right (2*k) bufCap
    nlinarith only [h,Nat.zero_le (q*q*k*k),Nat.zero_le (q*k*k),Nat.zero_le (q*q*k),Nat.zero_le (q*k),Nat.zero_le (k*k),Nat.zero_le (q*q),Nat.zero_le q,Nat.zero_le k]
  calc
    G.card ≤ L.card+S.card := (card_le_card cover).trans (card_union_le _ _)
    _ ≤ base*(k*k)+2*(2*q+3)^2*base*k := Nat.add_le_add lateBill storedBill
    _ = base*(k*k+2*(2*q+3)^2*k) := by ring
    _ ≤ ((k+1)*B)*(9*(q+2)^2*(k+1)^2) := Nat.mul_le_mul baseCap coeff
    _ = _ := by dsimp [B,bufferedGroupCoefficient];ring

#print axioms buffered_group
end
end DequeSplay.Relaxed.Trace
