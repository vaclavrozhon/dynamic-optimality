import SplayLaminar.SparsePhases

/-! Sum the three actual epochs of one atom. Unlike exhaustive traversal,
the last owner can retire arbitrarily many keys that were never requested. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

theorem has_span {c : Nat} {x : Nat} (mem : x∈E.initial) (col : E.atom x=c) : ∃l h,E.Span c l h := by
  let A:=E.initial.toKeyList.toFinset.filter (fun z=>E.atom z=c)
  have non:A.Nonempty:=⟨x,mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 mem),col⟩⟩
  let l:=A.min' non
  let h:=A.max' non
  have lc: E.atom l=c:=(mem_filter.1 (A.min'_mem non)).2
  have hc: E.atom h=c:=(mem_filter.1 (A.max'_mem non)).2
  refine ⟨l,h,A.min'_le _ (A.max'_mem non),?_⟩
  intro y ym
  constructor
  · intro cy
    have iy:y∈A:=mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 ym),cy⟩
    exact ⟨A.min'_le _ iy,A.le_max' _ iy⟩
  · rintro ⟨ly,yh⟩
    exact le_antisymm ((color_mono E.forks yh).trans_eq hc) (lc ▸ color_mono E.forks ly)

theorem terminal_population (c : Nat) (i : Fin E.dates) : (E.liveNames c i).card≤E.population c := by
  let S:=E.initial.toKeyList.filter (fun x=>decide (E.atom x=c))
  have sub:E.liveNames c i⊆S.toFinset:=by
    intro x xm
    obtain ⟨vis,al⟩:=E.mem_live.1 xm
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 (E.on_initial vis),decide_eq_true al.1⟩)
  exact (card_le_card sub).trans (List.toFinset_card_le _)

theorem no_later {c : Nat} (i : Fin E.dates)
    (done : ∀v : Fin E.dates,E.atom (E.word v)=c → v < i) : E.liveNames c i=∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro y ym
  obtain ⟨_,col,v,iv,o⟩:=E.mem_live.1 ym
  exact (done v ((E.owner_atom o).symm.trans col)).not_ge iv

theorem atom_total {C : Nat} (arm : ArmWord.Summable C) (c : Nat) :
    (∑i : Fin E.dates,(E.liveNames c i).card)≤(96*C+6)*E.budget c := by
  let O:=(univ : Finset (Fin E.dates)).filter (fun i=>E.atom (E.word i)=c)
  have test (i : Fin E.dates) : i∈O ↔ E.atom (E.word i)=c :=by simp [O]
  by_cases yes:O.Nonempty
  · let s:=O.min' yes
    let k:=O.max' yes
    have first: ∀i : Fin E.dates,E.atom (E.word i)=c → s ≤ i := fun i hi=>O.min'_le _ ((test _).2 hi)
    have last:∀i : Fin E.dates,E.atom (E.word i)=c → i≤k:=fun i hi=>O.le_max' _ ((test _).2 hi)
    have sm: E.atom (E.word s)=c:=(test s).1 (O.min'_mem yes)
    have km: E.atom (E.word k)=c:=(test k).1 (O.max'_mem yes)
    have sk:=first k km
    obtain ⟨l,h,span⟩:=E.has_span (E.present s) sm
    have initial:=E.before_first span s first
    have after:=E.after_first arm span sm km sk
    let F:=fun i=>(E.liveNames c i).card
    let A:=during 0 s.castSucc
    let B:=during s.castSucc k.castSucc
    have split : (∑i : Fin E.dates,F i)= F k+(∑i∈A,F i)+(∑i∈B,F i):=by
      calc
        (∑i : Fin E.dates,F i)=∑i∈insert k (A∪B),F i:=by
          symm
          apply sum_subset_zero_on_sdiff (subset_univ _)
          · intro i im
            have miss := (mem_sdiff.1 im).2
            have past : k < i :=by
              by_contra! before
              apply miss
              rcases before.eq_or_lt with eq|before
              · exact eq ▸ mem_insert_self ..
              · by_cases early:i<s
                · exact mem_insert_of_mem (mem_union_left _ (during_mem.2 ⟨Nat.zero_le _,early⟩))
                · exact mem_insert_of_mem (mem_union_right _ (during_mem.2 ⟨not_lt.1 early,before⟩))
            exact congrArg Finset.card (E.no_later i (fun v vm=>(last v vm).trans_lt past))
          · exact fun _ _=>rfl
        _=F k+(∑i∈A,F i)+(∑i∈B,F i):=by
          have sep : Disjoint A B:=disjoint_left.2 (fun _ ai bi=>(during_mem.1 ai).2.not_ge (during_mem.1 bi).1)
          have no:k∉A∪B:=by
            intro inside
            rcases mem_union.1 inside with a|b
            · exact (during_mem.1 a).2.not_ge sk
            · exact (during_mem.1 b).2.false
          rw [sum_insert no,sum_union sep,Nat.add_assoc]
    change (∑i : Fin E.dates,F i)≤_
    rw [split]
    have cap:=E.terminal_population c k
    have budgetCap : E.population c≤E.budget c:=by unfold budget;omega
    dsimp only [F,A,B]
    nlinarith only [initial,after,cap,budgetCap]
  · have none (i : Fin E.dates) : E.liveNames c i=∅:=E.no_later i (fun j own=>(yes ⟨j,(test _).2 own⟩).elim)
    simp [none]

#print axioms atom_total
end
end SplayLaminar.Preorder.PartialExecution
