import SplayLaminar.SparseTailWork
import SplayLaminar.SparseProperPhase

namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

theorem last_two_arms {C c l h : Nat} (arm : ArmWord.Summable C) {k : Fin E.dates}
    (span : E.Span c l h) (last : E.atom (E.word k)=c) (a b : Fin (E.dates+1))
    (ab : a≤b) (bk : b.val≤k.val) (inside : ∀i∈during a b,E.Internal c i) :
    (∑i∈during a b,(E.liveNames c i).card)≤2*((32*C+1)*E.budget c) := by
  let z:=E.word k
  let L:=fun i : Fin E.dates=>rowHits E.initial E.word i (E.tailLo c z l i.val) z
  let R:=fun i : Fin E.dates=>rowHits E.initial E.word i z (E.tailHi c z h i.val)
  have each (i : Fin E.dates) (im:i∈during a b) : (E.liveNames c i).card≤(L i).length+(R i).length:=by
    have u:i≤k:=((during_mem.1 im).2.trans_le bk).le
    have sub:E.liveNames c i⊆(L i).toFinset ∪ (R i).toFinset:=by
      intro y ym
      obtain ⟨hit,live⟩:=E.mem_live.1 ym
      rcases le_total y z with lt|gt
      · exact mem_union_left _ (List.mem_toFinset.2 ((E.lower_hits span last u).2 ⟨hit,live,lt⟩))
      · exact mem_union_right _ (List.mem_toFinset.2 ((E.upper_hits span last u).2 ⟨hit,live,gt⟩))
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
  have both:=sum_le_sum each
  rw [sum_add_distrib] at both
  have low:=E.lower_tail_work arm span last a b ab bk inside
  have high:=E.upper_tail_work arm span last a b ab bk inside
  change (∑i∈during a b,(L i).length)≤_ at low
  change (∑i∈during a b,(R i).length)≤_ at high
  omega

theorem after_first {C c l h : Nat} (arm : ArmWord.Summable C) {s k : Fin E.dates}
    (span : E.Span c l h) (start : E.atom (E.word s)=c) (last : E.atom (E.word k)=c) (sk : s≤k) :
    (∑i∈during s.castSucc k.castSucc,(E.liveNames c i).card)≤3*((32*C+1)*E.budget c) := by
  let A:=during s.castSucc k.castSucc
  let F:=A.filter (fun i=>¬E.Internal c i)
  by_cases non:F.Nonempty
  · let u:=F.max' non
    obtain ⟨time,bad⟩:=mem_filter.1 (F.max'_mem non)
    obtain ⟨su,uk⟩:=during_mem.1 time
    change s.val≤u.val at su
    change u.val<k.val at uk
    have wit:E.Above c u ∨ E.Below c u:=by
      unfold Internal at bad
      push Not at bad
      obtain ⟨⟨x,xm⟩,ne⟩:=bad
      obtain ⟨raw,live⟩:=E.mem_live.1 xm
      rcases lt_or_gt_of_ne ne with lo|hi
      · exact .inr ⟨lo,x,live,raw⟩
      · exact .inl ⟨hi,x,live,raw⟩
    have first : (∑i∈during s.castSucc u.succ,(E.liveNames c i).card)≤(32*C+1)*E.budget c:=by
      rcases wit with right|left
      · exact E.true_right_phase arm span start right _ _ (Nat.le_succ_of_le su) le_rfl le_rfl
      · exact E.true_left_phase arm span start left _ _ (Nat.le_succ_of_le su) le_rfl le_rfl
    have final:=E.last_two_arms arm span last u.succ k.castSucc (by exact uk) le_rfl (by
      intro i im
      by_contra fail
      obtain ⟨ui,ik⟩:=during_mem.1 im
      change u.val+1 ≤ i.val at ui
      exact (not_le_of_gt (show u < i from ui)) (F.le_max' i (mem_filter.2 ⟨during_mem.2 ⟨su.trans ((Nat.le_succ _).trans ui),ik⟩,fail⟩)))
    have split : A=during s.castSucc u.succ ∪ during u.succ k.castSucc :=by
      ext i
      change i∈during s.castSucc k.castSucc ↔ _
      simp only [mem_union,during_mem,Fin.val_castSucc,Fin.val_succ]
      omega
    have dis:Disjoint (during s.castSucc u.succ) (during u.succ k.castSucc):=disjoint_left.2
      (fun _ ai bi=>(during_mem.1 ai).2.not_ge (during_mem.1 bi).1)
    change (∑i∈A,_)≤_
    rw [split,sum_union dis]
    omega
  · have inside (i : Fin E.dates) (im:i∈A) : E.Internal c i:=by
      by_contra outside
      exact non ⟨i,mem_filter.2 ⟨im,outside⟩⟩
    have total:=E.last_two_arms arm span last s.castSucc k.castSucc sk le_rfl inside
    omega

theorem before_first {c l h : Nat} (span : E.Span c l h) (s : Fin E.dates)
    (first : ∀j : Fin E.dates,E.atom (E.word j)=c → s≤j) :
    (∑i∈during 0 s.castSucc,(E.liveNames c i).card)≤2*E.budget c := by
  let A:=during 0 s.castSucc
  have earlier (i) (im:i∈A) : i<s:= (during_mem.1 im).2
  have identify (i : Fin E.dates) (im:i∈A) (y) : y∈rowHits E.initial E.word i l h ↔ y∈E.liveNames c i:=by
    rw [E.rowHits_iff,E.mem_live]
    apply and_congr_right
    intro hit
    have col:=span.2 y (E.on_initial hit)
    refine ⟨fun hi=>?_,fun a=>col.1 a.1⟩
    let pos:=Nat.zero_lt_of_lt i.isLt
    let v:=E.owner pos y
    have own:E.Own v y:=E.owner_spec pos y
    have iV: i≤v:=(earlier i im).le.trans (first v ((E.owner_atom own).symm.trans (col.2 hi)))
    exact ⟨col.2 hi,v,iV,own⟩
  have exterior (i) (im:i∈A) : E.word i<l ∨ h<E.word i:=by
    by_contra! within
    exact (earlier i im).not_ge (first i ((span.2 _ (E.present i)).2 within))
  have rowReceipts (i) (im:i∈A) := E.pay_far c i (fun y ym=>(identify i im y).1 ym)
  have all:=sparse_singleton_span E.word E.initialBST E.present E.skeleton.word_injective span.1 0 s.castSucc
    (Nat.zero_le _) exterior (fun i im y ym=>let ⟨raw,a⟩:=E.mem_live.1 ((identify i im y).1 ym);E.true_hit_of_live a raw)
  have charged:=sum_le_sum rowReceipts
  rw [sum_add_distrib,←mul_sum] at charged
  have sizes:=E.population_cap (l:=l) (h:=h) (fun y ym yl yh=>(span.2 _ ym).2 ⟨yl,yh⟩)
  have rest:=(sum_le_sum_of_subset (f:=E.toll c) (subset_univ A))
  change (∑i∈A,_)≤_
  rw [sum_congr rfl (fun i im=>(E.live_hits (identify i im)).symm)]
  calc
    _ ≤ 5*(E.initial.toKeyList.filter (inRange l h)).length+
        7*(∑i∈A,positive E.initial E.word i l h)+(∑i∈A,(localReceipts E.initial E.word i l h).card) := all
    _ ≤ 5*E.population c + ∑i∈A,E.toll c i := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ sizes) charged
    _ ≤ 2*E.budget c := by unfold budget;omega

#print axioms after_first
#print axioms before_first
end
end SplayLaminar.Preorder.PartialExecution
