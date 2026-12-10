import Splay.CohortObserve
import Splay.AllAgeInventory

/-! Each literal adjacency is sent to a real pair of resident receipts,
and the unique rightmost key on a calendar row spends one endpoint charge. -/
namespace DequeSplay.Cohort
open Forest CohortBudget
noncomputable section
open Classical
namespace ActiveRow
variable {H : Trace}

theorem ordered_members (a : ActiveRow H) : a.members.Pairwise (·<·) := by
  obtain ⟨pre,post,eq⟩:=a.path
  have h:=roots_sorted (H.ordered a.date a.valid.le)
  rw [eq] at h
  exact (List.pairwise_append.mp (List.pairwise_append.mp h).1).2.1

def receipts (a : ActiveRow H) : List H.ResidentObservation :=
  (adj a.members).attach.map (fun p=>Classical.choose (a.observation (c:=p.val.1) (z:=p.val.2) p.property))

theorem receipt_fields (a : ActiveRow H) {o : H.ResidentObservation} (m : o∈a.receipts) :
    o.left.donor=a.donor ∧ o.row=a.date := by
  obtain ⟨p,_,rfl⟩:=List.mem_map.mp m
  have h:=Classical.choose_spec (a.observation (c:=p.val.1) (z:=p.val.2) p.property)
  exact ⟨h.1,h.2.2.2⟩

theorem receipt_keys (a : ActiveRow H) :
    a.receipts.map (fun o=>(o.left.target,o.right.target))=adj a.members := by
  unfold receipts
  rw [List.map_map]
  calc
    _ = (adj a.members).attach.map Subtype.val := by
      apply List.map_congr_left
      intro p _
      have h:=Classical.choose_spec (a.observation (c:=p.val.1) (z:=p.val.2) p.property)
      exact Prod.ext h.2.1 h.2.2.1
    _ = _ := List.attach_map_subtype_val _

theorem adj_seconds (xs : List Nat) : (adj xs).map Prod.snd = xs.tail := by
  induction xs using adj.induct with
  | case1 | case2 => simp [adj]
  | case3 x y xs ih => simp [adj,List.tail,ih]

theorem receipts_targets_nodup (a : ActiveRow H) : (a.receipts.map (fun o=>o.right.target)).Nodup := by
  have target := congrArg (List.map (Prod.snd (α:=Nat) (β:=Nat))) a.receipt_keys
  rw [List.map_map,adj_seconds] at target
  have sorted := a.ordered_members
  rw [show (a.receipts.map fun o=>o.right.target)=a.members.tail from target]
  exact sorted.imp (fun h=>Nat.ne_of_lt h) |>.sublist (List.tail_sublist _)

def price (h : Nat→Nat) (o : H.ResidentObservation) :=
  min (h o.left.donor) (h o.left.target) - min (h o.left.donor) (h o.right.target)

def nonlast (o : H.ResidentObservation) := (H.atTime o.row).roots.getLast? ≠ some o.right.target

def eligible (H : Trace) := H.observationPool.filter (fun o=>nonlast o)

theorem bill_real (a : ActiveRow H) (h : Nat→Nat) :
    bill (adj a.members) (drop (capped h a.donor))=bill a.receipts (price h) := by
  rw [←a.receipt_keys]
  unfold bill
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro o m
  simp only [Function.comp_apply,drop,capped,price,(a.receipt_fields m).1]

theorem row_payment (a : ActiveRow H) (h : Nat→Nat) :
    bill (adj a.members) (drop (capped h a.donor)) ≤
    (∑ o∈(eligible H).filter (fun o=>o.left.donor=a.donor ∧ o.row=a.date),price h o)+h a.donor := by
  let S:=a.receipts.toFinset
  let L:=S.filter nonlast
  let R:=S.filter (fun o=>¬nonlast o)
  have unique := a.receipts_targets_nodup
  have nd := List.Nodup.of_map _ unique
  have old : bill a.receipts (price h)=∑o∈S,price h o := by
    simpa only [S,bill] using (List.sum_toFinset (price h) nd).symm
  have right : R.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x xh y yh
    obtain ⟨xr,xc⟩:=Finset.mem_filter.mp xh
    obtain ⟨yr,yc⟩:=Finset.mem_filter.mp yh
    have xm:=List.mem_toFinset.mp xr
    have ym:=List.mem_toFinset.mp yr
    have same : x.right.target=y.right.target:=by
      have xt : (H.atTime x.row).roots.getLast?=some x.right.target:=Classical.byContradiction xc
      have yt : (H.atTime y.row).roots.getLast?=some y.right.target:=Classical.byContradiction yc
      rw [(a.receipt_fields xm).2] at xt
      rw [(a.receipt_fields ym).2] at yt
      exact Option.some.inj (xt.symm.trans yt)
    exact (List.nodup_map_iff_inj_on nd).mp unique x xm y ym same
  have small : ∀o∈R,price h o≤h a.donor := by
    intro o m
    have xm:=List.mem_toFinset.mp (Finset.mem_filter.mp m).1
    rw [price,(a.receipt_fields xm).1]; omega
  have paidR : (∑o∈R,price h o)≤h a.donor := by
    have sums:=Finset.sum_le_sum small
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sums
    exact sums.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (h a.donor) right)
  have sub : L ⊆ (eligible H).filter (fun o=>o.left.donor=a.donor ∧ o.row=a.date) := by
    intro o m
    obtain ⟨om,yes⟩:=Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨H.mem_observationPool _,yes⟩,a.receipt_fields (List.mem_toFinset.mp om)⟩
  rw [a.bill_real,old,←Finset.sum_filter_add_sum_filter_not S nonlast]
  exact Nat.add_le_add (Finset.sum_le_sum_of_subset sub) paidR

end ActiveRow
end
end DequeSplay.Cohort
