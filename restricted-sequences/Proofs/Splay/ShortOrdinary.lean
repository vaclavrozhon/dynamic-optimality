import Splay.ShortWord
import Splay.PassiveWindow

namespace DequeSplay.Relaxed.Cohort.ActiveRow
open Forest CohortBudget Finset
variable {κ : Nat} {H : Trace κ}
noncomputable section
open Classical

def observations (a : ActiveRow H) : List H.ShortObservation :=
  (adj a.shortWord).attach.map (fun i=>Classical.choose (a.short_observation (c:=i.val.1) (z:=i.val.2) i.property))

theorem obs_fields (a : ActiveRow H) {o : H.ShortObservation} (m : o∈a.observations) :
    o.left.donor=a.donor ∧ o.row=a.date := by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp m
  have f:=Classical.choose_spec (a.short_observation (c:=i.val.1) (z:=i.val.2) i.property)
  exact ⟨f.1,f.2.2.2⟩

theorem obs_keys (a : ActiveRow H) :
    a.observations.map (fun o=>(o.left.target,o.right.target))=adj a.shortWord := by
  unfold observations
  rw [List.map_map]
  calc
    _ = (adj a.shortWord).attach.map Subtype.val := by
      apply List.map_congr_left
      intro v _
      have f:=Classical.choose_spec (a.short_observation (c:=v.val.1) (z:=v.val.2) v.property)
      exact Prod.ext f.2.1 f.2.2.1
    _ = _ := List.attach_map_subtype_val _

private theorem adj_nodup {xs : List Nat} (nd : xs.Nodup) : (adj xs).Nodup := by
  have h : ((adj xs).map Prod.snd).Nodup := by
    rw [adj_seconds]
    exact nd.sublist (List.tail_sublist _)
  exact h.of_map _

theorem obs_nodup (a : ActiveRow H) : a.observations.Nodup := by
  have nd : (adj a.shortWord).Nodup:=adj_nodup ((a.ordered_members.imp Nat.ne_of_lt).filter _)
  rw [←a.obs_keys] at nd
  exact nd.of_map _

def priceShort (h : Nat→Nat) (o : H.ShortObservation) :=
  drop (capped h o.left.donor) (o.left.target,o.right.target)

theorem bill_short (a : ActiveRow H) (h : Nat→Nat) :
    bill (adj a.shortWord) (drop (capped h a.donor)) ≤
    ∑o∈H.shortPool.filter (fun o=>o.left.donor=a.donor ∧ o.row=a.date),priceShort h o := by
  rw [←a.obs_keys,bill_map]
  have eq : bill a.observations (fun x=>drop (capped h a.donor) (x.left.target,x.right.target)) =
      bill a.observations (priceShort h) :=by
    unfold bill
    congr 1
    apply List.map_congr_left
    intro o om
    simp [priceShort,(a.obs_fields om).1]
  rw [eq,bill,←List.sum_toFinset _ a.obs_nodup]
  apply Finset.sum_le_sum_of_subset
  intro o om
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.obs_fields (List.mem_toFinset.mp om)⟩

private theorem adj_remains {x y : Nat} {L : List Nat} (a : (x,y)∈adj L)
    (P : Nat→Bool) (px : P x=true) (py : P y=true) : (x,y)∈adj (L.filter P) := by
  obtain ⟨pre,post,br⟩:=DequeSplay.Cohort.list_adj_parts a
  rw [br,List.filter_append]
  simp only [List.filter_cons_of_pos,px,py]
  generalize (List.filter P pre)=q
  generalize (List.filter P post)=r
  induction q with
  | nil => simp [adj]
  | cons u us ih =>
    cases us with
    | nil => simp [adj]
    | cons v vs => exact List.mem_cons_of_mem _ ih

theorem ordinary_row (a : ActiveRow H) (v : a.donor<H.n) (op : H.op a.donor=.pop a.donor)
    (h : Nat→Nat) (eq : a.members=(track H a.donor v op).members a.date) :
    bill ((track H a.donor v op).activeRound a.date).ordinary
      (fun xy=>OwnerStep.loss h ⟨a.donor,xy.1,xy.2⟩) ≤ h a.donor+
        (∑o∈H.shortPool.filter (fun o=>o.left.donor=a.donor ∧ o.row=a.date),priceShort h o) := by
  let F:=track H a.donor v op
  have sub : ((F.activeRound a.date).ordinary).toFinset ⊆ (adj a.shortWord).toFinset := by
    intro e m
    obtain ⟨inside,f,fd,fz,ft⟩:=F.ordinary_mem.mp (List.mem_toFinset.mp m)
    rw [←eq] at inside
    obtain ⟨pre,post,L⟩:=DequeSplay.Cohort.list_adj_parts inside
    obtain ⟨r,rd,rx,rr⟩:=a.received e.1 (by simp [L])
    obtain ⟨s,sd,sy,sr⟩:=a.received e.2 (by simp [L])
    have capture : H.Capture a.date r.target s.target :=by rw [rx,sy,←fd,←fz,←ft];exact f.pair
    exact List.mem_toFinset.mpr (adj_remains inside _ (decide_eq_true
      (show H.atEndpoint a.donor a.date e.1 from ⟨r,s,rd,sd,rr,sr,capture,.inl rx.symm⟩)) (decide_eq_true
      (show H.atEndpoint a.donor a.date e.2 from ⟨r,s,rd,sd,rr,sr,capture,.inr sy.symm⟩)))
  have nd := (adj_nodup (a.ordered_members.imp Nat.ne_of_lt)).sublist
    (eq ▸ (F.activeRound a.date).ordered : (F.activeRound a.date).ordinary.Sublist (adj a.members))
  have nd' : (adj a.shortWord).Nodup:=adj_nodup ((a.ordered_members.imp Nat.ne_of_lt).filter _)
  have fee (e : Nat×Nat) : OwnerStep.loss h ⟨a.donor,e.1,e.2⟩=rise (capped h a.donor) e :=
    switch_drop h a.donor e.1 e.2
  simp_rw [fee]
  apply (show bill (F.activeRound a.date).ordinary (rise (capped h a.donor))≤
      bill (adj a.shortWord) (rise (capped h a.donor)) from ?_).trans
    ((row_rises h a.donor a.shortWord).trans (Nat.add_le_add_left (a.bill_short h) _))
  unfold bill
  rw [←List.sum_toFinset _ nd,←List.sum_toFinset _ nd']
  exact Finset.sum_le_sum_of_subset sub

end
end DequeSplay.Relaxed.Cohort.ActiveRow
