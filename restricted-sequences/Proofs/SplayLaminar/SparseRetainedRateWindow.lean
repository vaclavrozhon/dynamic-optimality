import SplayLaminar.SparseRetainedTailPrices
import SplayLaminar.SparseRetainedArms
import SplayLaminar.RetainedColorTime

namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open DequeSplay DequeSplay.StaticPath SplayLaminar.Packet
noncomputable section
variable (E:PartialExecution) (pos:0<E.dates)
open Execution
theorem mask_range {R:Finset Nat} {c:Nat} (ne:(E.maskOrigin R c).Nonempty) :
    ∃l h,Retained.Span E R c l h := by
  let A:=E.maskOrigin R c
  have low:=A.min'_mem ne
  have high:=A.max'_mem ne
  refine ⟨A.min' ne,A.max' ne,A.min'_le _ high,fun y ym=>?_⟩
  constructor
  · rintro ⟨a,b⟩
    exact le_antisymm ((color_mono _ b).trans_eq (mem_filter.1 high).2) ((mem_filter.1 low).2 ▸ color_mono _ a)
  · intro same
    have seen:y∈A:=mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 ym),same⟩
    exact ⟨A.min'_le _ seen,A.le_max' _ seen⟩

include pos
theorem mask_after_first_colors_at_rate {R:Finset Nat} (closed:E.skeleton.Closed R) (kept:(E.skeleton.rowsOf R).Nonempty) {c l h:Nat}
    (span:Retained.Span E R c l h) (s k:Fin E.dates)
    (start:s.val∈E.skeleton.atomOwners R c) (last:k.val∈E.skeleton.atomOwners R c) (sk:s ≤ k)
    (A B:Fin (E.dates+1)) (f:Nat → Nat) (mono:Monotone f) (marked:E.maskSingle R (during A B) f) (rates:ColorRates) :
    rates.den*periodSum (E.maskSites R c f) (during A B) s.castSucc k.castSucc ≤ 3*(rates.factor*E.maskBudget R c f (during A B) rates) := by
  let dates:=during s.castSucc k.castSucc
  let bad:=dates.filter (fun i=>¬Retained.Inside E pos R c i)
  let W:=during A B
  let sites:=E.maskSites R c f
  let price:=rates.factor*E.maskBudget R c f W rates
  have tail (a:Fin (E.dates+1)) (inner:∀i∈during a k.castSucc,Retained.Inside E pos R c i):rates.den*periodSum sites W a k.castSucc ≤ 2*price:=by
    apply clipped_period
    intro a' b' ab' aa' b'k within
    exact E.mask_tail_colors_at_rate pos closed kept span last a' b' ab' b'k (fun i im=>inner i (during_mem.2
      ⟨(show a.val ≤ a'.val from aa').trans (during_mem.1 im).1,(during_mem.1 im).2.trans_le b'k⟩)) f mono W within marked rates
  by_cases non:bad.Nonempty
  · let u:=bad.max' non
    obtain ⟨when,off⟩:=mem_filter.1 (bad.max'_mem non)
    obtain ⟨su,uk⟩:=during_mem.1 when
    change s.val ≤ u.val at su
    change u.val < k.val at uk
    have external:Retained.RightWitness E pos R c u∨Retained.LeftWitness E pos R c u:=by
      unfold Retained.Inside at off
      push Not at off
      obtain ⟨y,hit,live,other⟩:=off
      rcases lt_or_gt_of_ne other with lower|higher
      · exact .inr ⟨lower,y,live,hit⟩
      · exact .inl ⟨higher,y,live,hit⟩
    have first:rates.den*periodSum sites W s.castSucc u.succ ≤ price:=by
      apply clipped_period
      intro a' b' ordered startAt stopAt within
      rcases external with right|left
      · exact E.mask_right_colors_at_rate pos closed kept span right start a' b' ordered startAt stopAt f mono W within marked rates
      · exact E.mask_left_colors_at_rate pos closed kept span left start a' b' ordered startAt stopAt f mono W within marked rates
    have rest:=tail u.succ (fun i im=>by
      by_contra wrong
      obtain ⟨ui,ik⟩:=during_mem.1 im
      change u.val+1 ≤ i.val at ui
      exact (not_le_of_gt (show u  <  i from ui)) (bad.le_max' i (mem_filter.2 ⟨during_mem.2 ⟨su.trans ((Nat.le_succ _).trans ui),ik⟩,wrong⟩)))
    change rates.den*periodSum sites W s.castSucc k.castSucc ≤ 3*price
    rw [period_cut sites W (show s.castSucc ≤ u.succ from su.trans (Nat.le_succ _)) (show u.succ ≤ k.castSucc from uk),Nat.mul_add]
    omega
  · have all (i:Fin E.dates) (im:i∈dates):Retained.Inside E pos R c i:=by
      by_contra wrong
      exact non ⟨i,mem_filter.2 ⟨im,wrong⟩⟩
    have lastOnly:=tail s.castSucc all
    change rates.den*periodSum sites W s.castSucc k.castSucc ≤ 3*price
    omega

theorem mask_atom_colors_at_rate {R:Finset Nat} (closed:E.skeleton.Closed R) (c:Nat) (A B:Fin (E.dates+1))
    (f:Nat → Nat) (mono:Monotone f) (marked:E.maskSingle R (during A B) f) (rates:ColorRates) :
    rates.den*(∑i∈during A B,E.maskSites R c f i) ≤ rates.combined*E.maskBudget R c f (during A B) rates := by
  let O:=E.skeleton.atomOwners R c
  let W:=during A B
  let sites:=E.maskSites R c f
  let price:=E.maskBudget R c f W rates
  have vanished (i:Fin E.dates) (old:∀v∈O,v  <  i.val):sites i=0:=by
    have none:E.maskNames R c i=∅:=by
      apply eq_empty_iff_forall_notMem.2
      intro y site
      obtain ⟨_,col,v,vm,iv,owns⟩:=(E.mask_mem pos closed).1 site
      have vm':v∈O:=mem_filter.2 ⟨vm,(E.skeleton.owned_color (E.skeleton.row_mem (mem_range.1 (mem_filter.1 vm).1)) owns).symm.trans col⟩
      exact (old v vm').not_ge iv
    simp [sites,maskSites,none]
  by_cases non:O.Nonempty
  · let s:Fin E.dates:=⟨O.min' non,mem_range.1 (mem_filter.1 (mem_filter.1 (O.min'_mem non)).1).1⟩
    let k:Fin E.dates:=⟨O.max' non,mem_range.1 (mem_filter.1 (mem_filter.1 (O.max'_mem non)).1).1⟩
    have sm:s.val∈O:=O.min'_mem non
    have km:k.val∈O:=O.max'_mem non
    have sk:s ≤ k:=O.min'_le _ km
    have kept:(E.skeleton.rowsOf R).Nonempty:=⟨_,(mem_filter.1 sm).1⟩
    have population:(E.maskOrigin R c).Nonempty:=
      ⟨E.word s,mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (E.present s)),(mem_filter.1 sm).2⟩⟩
    obtain ⟨l,h,span⟩:=E.mask_range population
    have before:rates.den*periodSum sites W 0 s.castSucc ≤ 16*price:=by
      apply clipped_period
      intro a' b' ordered _ stopAt within
      exact E.mask_first_colors pos closed kept span a' b' ordered (fun u um=>(show b'.val ≤ s.val from stopAt).trans (O.min'_le _ um)) f mono W within rates
    have proper:=E.mask_after_first_colors_at_rate pos closed kept span s k sm km sk A B f mono marked rates
    change rates.den*periodSum sites W s.castSucc k.castSucc ≤ 3*(rates.factor*price) at proper
    have center:rates.den*sites k ≤ price:=by
      have enough:sites k ≤ ((E.maskOrigin R c).image f).card:=card_le_card (image_subset_image (fun _ ym=>E.mask_origin ym))
      have high:=rates.start
      have power:=Nat.mul_le_mul high (enough.trans (Nat.le_succ _))
      exact power.trans (by dsimp [price,maskBudget];omega)
    have all:=Nat.mul_le_mul_left rates.den (prefix_bill sites W k (fun i ki=>vanished i (fun v vm=>(O.le_max' v vm).trans_lt ki)))
    rw [period_cut sites W (a:=0) (b:=s.castSucc) (c:=k.castSucc) (Fin.zero_le _) (by exact sk),Nat.mul_add,Nat.mul_add] at all
    change rates.den*(∑i∈W,sites i) ≤ rates.combined*price
    unfold ColorRates.combined
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · have zero (i:Fin E.dates):E.maskSites R c f i=0:=vanished i (fun v vm=>False.elim (non ⟨v,vm⟩))
    simp only [zero,sum_const_zero,Nat.mul_zero,Nat.zero_le]


#print axioms mask_atom_colors_at_rate
end
end SplayLaminar.Preorder.PartialExecution
