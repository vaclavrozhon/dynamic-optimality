import Splay.SyntheticRows

/-! Actual pair captures generate synthetic receipts whenever their child
is not individually promoted before the donor's true retirement. -/
namespace DequeSplay
open Forest
namespace Forest

theorem edge_owner {s : Forest} {u z : Nat} (h : (u,z)∈s.edges) :
    ∃K, s.Has u K ∧ z∈K.roots := by
  induction s with
  | nil => simp [edges] at h
  | cons a A rest ih jh =>
    simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq] at h
    rcases h with (⟨_,m,rfl,rfl⟩|h)|h
    · exact ⟨A,by simp,m⟩
    · obtain ⟨K,own,m⟩ := ih h
      exact ⟨K,by simp [own],m⟩
    · obtain ⟨K,own,m⟩ := jh h
      exact ⟨K,by simp [own],m⟩

end Forest
namespace Step

theorem departure {t a op b x} (s : Step t a op b) (m : x∈a.labels) (gone : x∉b.labels) :
    op=.pop x := by
  cases s with
  | push | pushMax => simp [one,labels,m] at gone
  | shift => exact (gone (by simpa [one,labels,List.append_assoc] using m)).elim
  | pop => simp [labels] at m gone; grind

theorem keep_edge {t a op b p z} (s : Step t a op b) (m : (p,z)∈a.edges) (early : t<p)
    (no : ¬op.Far z) : (p,z)∈b.edges := by
  cases s with
  | push | pushMax => simp [one,edges,m]
  | shift pre kids Y u y =>
    have ne : y≠z := fun h=>no (.inl (congrArg Op.shift h))
    simp only [edges_append,one,edges,roots_append,roots,List.map_append,List.map_cons,List.map_nil,
      List.append_nil,List.mem_append,List.mem_cons,Prod.mk.injEq] at m ⊢
    grind
  | pop kids rest =>
    simp only [edges,List.mem_append,List.mem_map,Prod.mk.injEq] at m
    simp only [edges_append,List.mem_append,pairOff_edges]
    grind

theorem pop_releases {t a b p z} (s : Step t a (.pop p) b) (o : a.Ordered)
    (m : (p,z)∈a.edges) : z∈b.roots := by
  obtain ⟨eq,kids,rest,rfl,rfl⟩ := s.next_pop
  obtain ⟨K,own,child⟩ := edge_owner m
  have same := has_unique o own (show (cons p kids rest).Has p kids by simp)
  subst K; simp [child]

end Step
namespace Trace

theorem exact_death (H : Trace) {t x} (valid : t≤H.n) (key : x∈(H.atTime t).labels) :
    x<H.n ∧ H.op x=.pop x := by
  have future := H.live_before_death valid key
  have endLt : x<H.n := by
    apply Nat.lt_of_not_ge; intro late
    have atEnd := H.survives_until valid (by omega) key late
    simp [H.finish,labels] at atEnd
  refine ⟨endLt,(H.step x endLt).departure (H.survives_until future (by omega) key (by omega)) ?_⟩
  intro live
  have := H.live_before_death (by omega : x+1≤H.n) live
  omega

theorem capture_installs (H : Trace) {v p z} (valid : v<H.n) (h : H.Capture v p z) :
    H.op v=.pop v ∧ (p,z)∈(H.atTime (v+1)).edges := by
  have s := H.step v valid
  unfold Capture pairs at h
  cases hop : H.op v <;> rw [hop] at h <;> try simp at h
  rw [hop] at s
  obtain ⟨rfl,kids,rest,before,after⟩ := s.next_pop
  simp only [before] at h
  exact ⟨rfl,by rw [after]; simp [Forest.pairOff_edges,h]⟩

/-- The hypothesis ranges over all intervening genuine operations. A later
far event at the donor's deletion date is impossible since that row is a pop. -/
theorem clean_receipt (H : Trace) {v p z} (valid : v<H.n) (pair : H.Capture v p z)
    (clean : ∀t, v<t → t<p → ¬(H.op t).Far z) :
    ∃e : H.Receipt, e.donor=p ∧ e.target=z ∧ e.acquire=v := by
  obtain ⟨source,edge⟩ := H.capture_installs valid pair
  have lives := (H.atTime (v+1)).edge_labels edge
  have late := H.live_before_death (by omega) lives.1
  obtain ⟨endP,retired⟩ := H.exact_death (by omega) lives.1
  obtain ⟨pr,zr,lt,_⟩ := (H.capture_path pair).interior (H.ordered v (by omega))
  obtain ⟨f,tag⟩ := H.tag_exists (by omega) (root_mem zr)
  have endEdge : (p,z)∈(H.atTime p).edges :=
    interval_induction (P:=fun t=>(p,z)∈(H.atTime t).edges) late edge
      (fun t lo hi m=>(H.step t (by omega)).keep_edge m hi (clean t (by omega) hi))
  have endStep := H.step p endP
  rw [retired] at endStep
  have activated := endStep.pop_releases (H.ordered p (by omega)) endEdge
  have original := tag
  obtain ⟨fv,ef,no⟩ := tag
  have finalTag : H.Tag (p+1) z f := by
    refine ⟨by omega,ef,?_⟩
    intro u fu up root
    rcases Nat.lt_trichotomy u v with earlier|rfl|later
    · exact no u fu earlier root
    · simp [source,Op.Root,Op.Far] at root
    · rcases Nat.lt_or_ge u p with before|last
      · rcases root with born|far
        · have s := H.step u (by omega)
          have present := H.survives_until (by omega : v≤u) (by omega) (root_mem zr) (by omega)
          exact (s.born (Or.inl born)).2.1 present
        · exact clean u later before far
      · have eq : u=p := by omega
        simp [eq,retired,Op.Root,Op.Far] at root
  exact ⟨⟨p,z,v,f,endP,by omega,pair,original,activated,finalTag⟩,rfl,rfl,rfl⟩

end Trace
end DequeSplay

