import Splay.RelaxedCohortObserve
/-! Each literal adjacency is sent to a real pair of resident receipts,
and the unique rightmost key on a calendar row spends one endpoint charge. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open DequeSplay.Cohort (roots_sorted)
open Forest CohortBudget
noncomputable section
open Classical
namespace ActiveRow
variable {H : Trace κ}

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

theorem bill_real (a : ActiveRow H) (h : Nat→Nat) :
    bill (adj a.members) (drop (capped h a.donor))=bill a.receipts (price h) := by
  rw [←a.receipt_keys]
  unfold bill
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro o m
  simp only [Function.comp_apply,drop,capped,price,(a.receipt_fields m).1]

theorem row_payment (a : ActiveRow H) (h : Nat→Nat) (valid : a.donor<H.n)
    (pop : H.op a.donor=.pop a.donor) (date : a.date∈(track H a.donor valid pop).dates) :
    bill (adj a.members) (drop (capped h a.donor)) ≤
    (∑ o∈(productiveObs H).filter (fun o=>o.left.donor=a.donor ∧ o.row=a.date),price h o) := by
  have nodup:= a.receipts_targets_nodup.of_map _
  rw [a.bill_real,bill,←List.sum_toFinset _ nodup]
  apply Finset.sum_le_sum_of_subset
  intro o here
  obtain ⟨donor,row⟩:=a.receipt_fields (List.mem_toFinset.mp here)
  apply Finset.mem_filter.mpr ⟨?_,donor,row⟩
  apply (productive_mem _).mpr
  have eq {p} (ow : o.left.donor=p) (v : p<H.n) (e : H.op p=.pop p)
      (actual : o.row∈(track H p v e).dates) :
      o.row∈(track H o.left.donor o.left.valid (receipt_donor_pop o.left)).dates := by
    subst p; exact actual
  exact eq donor valid pop (row ▸ date)

end ActiveRow
end
end DequeSplay.Relaxed.Cohort
