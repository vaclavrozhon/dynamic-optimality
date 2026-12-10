import Splay.RelaxedActivity

namespace DequeSplay.Relaxed
open CohortBudget
namespace Trace
variable {κ : Nat}

def rawPairs (H : Trace κ) := (List.range H.n).flatMap H.pairs

theorem rawPairs_length (H : Trace κ) : H.rawPairs.length=H.cost := by
  simp [rawPairs,cost,List.length_flatMap]

private theorem match_links_nodup (m : SpineMatch) (ord : m.before.Ordered) : m.links.Nodup := by
  induction m with
  | done => exact List.nodup_nil
  | single x X m ih =>
    exact ih (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1
  | pair x X y Y m ih =>
    have oa := List.pairwise_cons.mp ord
    have ob := (List.pairwise_append.mp oa.2).2.1
    have old := (List.pairwise_append.mp (List.pairwise_cons.mp ob).2).2.1
    apply List.nodup_cons.mpr
    refine ⟨?_,ih old⟩
    intro hit
    have inside := Forest.root_mem (m.links_inputs _ _ hit).1
    have lt := oa.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ inside)))
    omega

theorem Step.pair_nodup {s o es b t} (step : Step κ t s o es b) (ord : s.Ordered) : es.Nodup := by
  cases step with
  | push | pushMax | shift => exact List.nodup_nil
  | pop K m bound =>
    exact match_links_nodup m (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1

theorem pairs_nodup (H : Trace κ) {t} (v : t<H.n) : (H.pairs t).Nodup :=
  Step.pair_nodup (H.step t v) (H.ordered t v.le)

theorem pool_iff (H : Trace κ) {t p z : Nat} :
    (⟨t,(p,z)⟩ : PairCode) ∈ H.pairPool ↔ t<H.n ∧ H.Capture t p z := by
  simp [pairPool,Capture]

def dirtyCode (H : Trace κ) (a : PairCode) := ∃f, a.1<f ∧ f<a.2.1 ∧ (H.op f).Far a.2.2

noncomputable def dirtyPairs (H : Trace κ) : Finset PairCode := by
  classical
  exact H.pairPool.filter (H.dirtyCode ·)

theorem dirty_count (H : Trace κ) : H.dirtyPairs.card≤H.n := by
  classical
  let fn (a : PairCode) := if h : H.dirtyCode a then (H.firstFar_exists h).choose else 0
  have first (a : PairCode) (m : a∈H.dirtyPairs) : H.FirstFar a.1 a.2.1 a.2.2 (fn a) := by
    have d := (Finset.mem_filter.mp m).2
    simpa only [fn,dif_pos d] using (H.firstFar_exists d).choose_spec
  have admiss (a : PairCode) (m : a∈H.dirtyPairs) : a.1<H.n ∧ H.Capture a.1 a.2.1 a.2.2 :=
    H.pool_iff.mp (Finset.mem_filter.mp m).1
  have bound := Finset.card_le_card_of_injOn (s:=H.dirtyPairs) (t:=Finset.range H.n) fn (by
    intro a m
    obtain ⟨v,cap⟩ := admiss a m
    have live := (H.exact_death (by omega : a.1+1≤H.n)
      ((H.atTime (a.1+1)).edge_labels (H.capture_installs v cap).2).1).1
    have early := (first a m).2.1
    exact Finset.mem_range.mpr (by omega)) (by
    rintro ⟨u,p,z⟩ m ⟨v,q,y⟩ n eq
    obtain ⟨uu,pp⟩ := admiss _ m
    obtain ⟨vv,qq⟩ := admiss _ n
    obtain ⟨uv,pq,zy⟩ := H.firstFar_unique uu vv pp qq (first _ m) (eq.symm ▸ first _ n)
    dsimp at uv pq zy
    subst v; subst q; subst y; rfl)
  simpa using bound

theorem pool_card (H : Trace κ) : H.pairPool.card=H.rawPairs.length := by
  classical
  rw [pairPool,Finset.card_sigma,H.rawPairs_length]
  have one : ∀t∈Finset.range H.n, (H.pairs t).toFinset.card=(H.pairs t).length :=
    fun t m => List.toFinset_card_of_nodup (H.pairs_nodup (Finset.mem_range.mp m))
  rw [Finset.sum_congr rfl one]
  have same : (List.range H.n).toFinset=Finset.range H.n := by ext a; simp
  simpa only [same,cost] using List.sum_toFinset (fun t=>(H.pairs t).length) (List.nodup_range (n:=H.n))

theorem all_receipts_cost (H : Trace κ) :
    Fintype.card H.Receipt ≤ H.rawPairs.length ∧ H.rawPairs.length ≤ H.n+Fintype.card H.Receipt := by
  classical
  have lower := Finset.card_le_card_of_injOn (s:=(Finset.univ : Finset H.Receipt)) (t:=H.pairPool)
    Receipt.pairCode (fun e _=>e.in_pool) (Receipt.pairCode_inj H).injOn
  rw [H.pool_card,Finset.card_univ] at lower
  refine ⟨lower,?_⟩
  have sub : H.pairPool ⊆ H.dirtyPairs ∪ (Finset.univ : Finset H.Receipt).image Receipt.pairCode := by
    rintro ⟨v,p,z⟩ m
    by_cases d : H.dirtyCode ⟨v,(p,z)⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,d⟩)
    · obtain ⟨vH,cap⟩ := H.pool_iff.mp m
      obtain ⟨e,da,ta,ac⟩ := H.clean_receipt vH cap (fun t lo hi f=>d ⟨t,lo,hi,f⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,by
        simp only [Receipt.pairCode,da,ta,ac]⟩)
  rw [←H.pool_card, ←Finset.card_univ (α:=H.Receipt)]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add H.dirty_count Finset.card_image_le))

noncomputable def nonGrowPool (H : Trace κ) :=
  H.pairPool.filter (fun a => rank H.activity a.2.2 ≤ rank H.activity a.2.1)

theorem raw_nongrowth_exact (H : Trace κ) :
    bill H.rawPairs (nongrowth (rank H.activity))=H.nonGrowPool.card := by
  classical
  let test := fun a : Nat×Nat => decide (rank H.activity a.2 ≤ rank H.activity a.1)
  let rows := Finset.range H.n
  have same : H.nonGrowPool = rows.sigma (fun t => ((H.pairs t).filter test).toFinset) := by
    ext a
    rcases a with ⟨v,p,z⟩
    simp [nonGrowPool,pairPool,rows,test,and_assoc]
  rw [same, Finset.card_sigma]
  have card (t) (m : t∈rows) : ((H.pairs t).filter test).toFinset.card =
      bill (H.pairs t) (nongrowth (rank H.activity)) := by
    rw [List.toFinset_card_of_nodup ((H.pairs_nodup (Finset.mem_range.mp m)).filter _), filter_len]
    simp only [test,decide_eq_true_eq]
    rfl
  rw [Finset.sum_congr rfl card]
  have eq := List.sum_toFinset (fun t=>bill (H.pairs t) (nongrowth (rank H.activity)))
    (List.nodup_range (n:=H.n))
  change bill ((List.range H.n).flatMap H.pairs) _ = _
  rw [bill_flatMap]
  have natRange : (List.range H.n).toFinset=rows := by ext x; simp [rows]
  rw [natRange] at eq
  exact eq.symm

noncomputable def nonGrowReceipts (H : Trace κ) : Finset H.Receipt := by
  classical
  exact Finset.univ.filter (fun e => rank H.activity e.target ≤ rank H.activity e.donor)

theorem raw_nongrowth_le (H : Trace κ) :
    bill H.rawPairs (nongrowth (rank H.activity)) ≤ H.n+H.nonGrowReceipts.card := by
  classical
  have sub : H.nonGrowPool ⊆ H.dirtyPairs ∪ H.nonGrowReceipts.image Receipt.pairCode := by
    rintro ⟨v,p,z⟩ m
    obtain ⟨inP,ng⟩ := Finset.mem_filter.mp m
    by_cases d : H.dirtyCode ⟨v,(p,z)⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inP,d⟩)
    · obtain ⟨vH,cap⟩ := H.pool_iff.mp inP
      obtain ⟨e,da,ta,ac⟩ := H.clean_receipt vH cap (fun t lo hi f=>d ⟨t,lo,hi,f⟩)
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨e,by simpa [nonGrowReceipts,da,ta] using ng,by
        simp only [Receipt.pairCode,da,ta,ac]⟩
  rw [raw_nongrowth_exact]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add H.dirty_count Finset.card_image_le))

end Trace
end DequeSplay.Relaxed
