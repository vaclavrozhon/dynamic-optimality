import Splay.CohortBudgetColumns
import Splay.CohortRealRounds

/-! Every member of the actual donor cohort comes from one and only one
persistent signed receipt on that donor, and conversely. -/
namespace DequeSplay.Cohort
open Forest CohortBudget

theorem release_donor (H : Trace) (p : Nat) : (release H p).donor=p := by
  classical
  unfold release
  split <;> rfl

theorem receipt_donor_pop {H : Trace} (e : H.Receipt) : H.op e.donor=.pop e.donor := by
  have valid := lt_trans e.before e.valid
  have edge := H.capture_installs valid e.pair
  have donor := ((H.atTime (e.acquire+1)).edge_labels edge.2).1
  exact (H.exact_death (by omega : e.acquire+1≤H.n) donor).2

theorem names_length (H : Trace) {p : Nat} (valid : p<H.n) :
    (names H p p).length = ((Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)).card := by
  classical
  let E := (Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)
  let f := fun e : H.Receipt => (e.acquire,e.target)
  have nd : (acquisitions H p p).Nodup := (chrono H p p (Nat.le_of_lt valid)).imp
    (fun {a b} lt eq=>Nat.ne_of_lt lt (congrArg Prod.fst eq))
  have same : (acquisitions H p p).toFinset = E.image f := by
    ext pair
    obtain ⟨v,y⟩ := pair
    constructor
    · intro m
      obtain ⟨e,d,t,a⟩ := of_mem_receipt valid (List.mem_toFinset.mp m)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,by simp [f,t,a]⟩
    · intro m
      obtain ⟨e,inside,equal⟩ := Finset.mem_image.mp m
      have a : e.acquire=v := congrArg Prod.fst equal
      have t : e.target=y := congrArg Prod.snd equal
      have d := (Finset.mem_filter.mp inside).2
      exact List.mem_toFinset.mpr (by simpa only [d,a,t] using receipt_mem e)
  rw [names,List.length_map,←List.toFinset_card_of_nodup nd,same]
  apply Finset.card_image_of_injOn
  intro a ma b mb eq
  exact a.same_pair b ((Finset.mem_filter.mp ma).2.trans (Finset.mem_filter.mp mb).2.symm)
    (congrArg Prod.snd eq)

theorem release_children (H : Trace) {p : Nat} (valid : p<H.n) :
    (release H p).children.length =
      ((Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)).card := by
  classical
  by_cases pop : H.op p=.pop p
  · simp only [release,dif_pos (And.intro valid pop),releaseOf]
    exact names_length H valid
  · have none : ((Finset.univ : Finset H.Receipt).filter (fun e=>e.donor=p)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e m
      have same := (Finset.mem_filter.mp m).2
      exact pop (same ▸ receipt_donor_pop e)
    simp [release, valid,pop,none]

noncomputable def familyOfRounds (H : Trace)
    (rounds : ∀ p, p<H.n → (release H p).rounds.length ≤ 1+(1+(release H p).children.length).log2) :
    H.ReleaseFamily where
  atDonor := release H
  donor := fun p _=>release_donor H p
  children := fun _ v=>(release_children H v).le
  roundCount := rounds

end DequeSplay.Cohort
