import Splay.RelaxedCohortCounts
import Splay.PassiveAge
import Splay.RelaxedPool
/-! Weight every true resident adjacency by one plus the number of earlier
multi-member rounds. Halving pays the entire age sum from the original
cohort size, with a constant independent of the longest-lived release. -/
namespace DequeSplay.Relaxed.Cohort
variable {κ : Nat}
open CohortBudget
noncomputable section
open Classical

private theorem ordered_age_sum (ts : List Nat) (m : Nat→Nat) (B cap a : Nat)
    (order : ts.Pairwise (·<·)) (bounded : ∀t∈ts,m t≤cap)
    (half : ∀u∈ts,∀v∈ts,u<v → (B+2)*m v≤(B+1)*m u) :
    bill ts (fun t=>(a+1+(ts.filter (·<t)).length)*m t) ≤ (a+B+2)*((B+2)*cap) := by
  induction ts generalizing a cap with
  | nil => simp
  | cons u ts ih =>
    have ord := List.pairwise_cons.mp order
    have upper := bounded u List.mem_cons_self
    have cut : ts.filter (·<u)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro t mt
      have := ord.1 t mt
      simp [Nat.not_lt_of_ge (by omega : u≤t)]
    have lo : ∀t∈ts,m t≤ ((B+1)*m u)/(B+2) := by
      intro t mt
      have h:=half u List.mem_cons_self t (List.mem_cons_of_mem _ mt) (ord.1 t mt)
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      simpa [Nat.mul_comm] using h
    have twice : (B+2)*(((B+1)*m u)/(B+2))≤(B+1)*m u := Nat.mul_div_le ..
    have below := ih (((B+1)*m u)/(B+2)) (a+1) ord.2 lo (fun x mx y my=>half x
      (List.mem_cons_of_mem _ mx) y (List.mem_cons_of_mem _ my))
    have score (t : Nat) (mt : t∈ts) :
        (a+1+((u::ts).filter (·<t)).length)*m t =
        ((a+1)+1+(ts.filter (·<t)).length)*m t := by
      simp [ord.1 t mt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      omega
    rw [bill_cons]
    have eq : bill ts (fun t=>(a+1+((u::ts).filter (·<t)).length)*m t) =
        bill ts (fun t=>((a+1)+1+(ts.filter (·<t)).length)*m t) := by
      unfold bill
      rw [List.map_congr_left score]
    rw [eq]
    have cutZero : ((u::ts).filter (·<u)).length=0 := by simp [cut]
    rw [cutZero,Nat.add_zero]
    have scaled:=Nat.mul_le_mul_left (a+1+B+2) twice
    have hi:=Nat.mul_le_mul_left (a+B+2) (Nat.mul_le_mul_left (B+2) upper)
    nlinarith only [below,scaled,hi]

private def oldDonorObs (H : Trace κ) (p : Nat) := (paidObs H).filter (fun o=>o.left.donor=p)

theorem paid_one_donor_ages {q : Nat} (H : Trace κ) (w : H.PaidWidth q) (p : Nat) :
    (∑o∈oldDonorObs H p,(1+paidAge o)) ≤ (q+3)^2*(release H p).children.length := by
  by_cases real : p<H.n ∧ H.op p=.pop p
  · let F:=track H p real.1 real.2
    let E:=oldDonorObs H p
    let D:=F.paidDates.toFinset
    let R:=fun t : Nat => E.filter (fun o=>o.row=t)
    let rank:=fun t : Nat => (F.paidDates.filter (·<t)).length
    let m:=fun t : Nat => (F.members t).length
    have nd : F.paidDates.Nodup := ((List.nodup_range (n:=H.n)).filter _).filter _
    have ownerOf {o : H.ResidentObservation} (oo : o∈E) :=
      (Finset.mem_filter.mp oo).2
    have occupied : ∀o∈E,o.row∈D := fun o oo=>List.mem_toFinset.mpr
      (paidObs_dates o (Finset.mem_filter.mp oo).1 (ownerOf oo) real.1 real.2)
    have rankEq (t : Nat) : (D.filter (·<t)).card=rank t := by
      have eq : (F.paidDates.filter (·<t)).toFinset=D.filter (·<t) := by ext u; simp [D]
      exact eq ▸ List.toFinset_card_of_nodup (nd.filter (·<t))
    have age (o) (oo : o∈E) : paidAge o=rank o.row :=
      (paidAge_eq o (ownerOf oo) real.1 real.2).trans (rankEq _)
    have width (t : Nat) (_mt : t∈D) : (R t).card≤ m t := by
      have inject := Finset.card_le_card_of_injOn (s:=R t) (t:=(F.members t).toFinset)
        (fun o=>o.left.target) (by
          intro o oo
          obtain ⟨ee,rr⟩:=Finset.mem_filter.mp oo
          have hit:=(observed_members o (ownerOf ee) real.1 real.2).1
          exact List.mem_toFinset.mpr (rr ▸ hit)) (by
          intro o mo q mq same
          exact o.root_and_row_unique q same
            ((Finset.mem_filter.mp mo).2.trans (Finset.mem_filter.mp mq).2.symm))
      exact inject.trans (List.toFinset_card_le _)
    let weights:=fun t=>((1+rank t)*m t)
    have cost := ordered_age_sum F.paidDates m (q+1) (names H p p).length 0
      ((List.pairwise_lt_range.filter _).filter _) (by
        intro t mt
        have res:=F.mem_dates.mp (F.paid_mem.mp mt).1
        have shr:=(F.shrinks (Nat.le_refl _) res.2.1 (Nat.le_of_lt res.1)).length_le
        rw [F.initial] at shr
        exact shr) (by
        intro u mu v mv uv
        have h:=F.paid_between w mu uv (Nat.le_of_lt (F.mem_dates.mp (F.paid_mem.mp mv).1).1)
        exact SplayDefect.weighted_shrink h.1 h.2)
    simp only [Nat.zero_add] at cost
    change bill F.paidDates weights ≤ (q+3)*((q+3)*(names H p p).length) at cost
    have sum := List.sum_toFinset weights nd
    change ∑t∈D, weights t = bill F.paidDates weights at sum
    have per (t : Nat) (mt : t∈D) :
        (∑o∈R t,(1+paidAge o)) ≤ weights t := by
      have changeAge : (∑o∈R t,(1+paidAge o))=(R t).card*(1+rank t) := by
        rw [←Nat.nsmul_eq_mul,←Finset.sum_const]
        apply Finset.sum_congr rfl
        intro o mo
        obtain ⟨oe,row⟩:=Finset.mem_filter.mp mo
        simp [age _ oe,row]
      rw [changeAge]
      have bound:=Nat.mul_le_mul_right (1+rank t) (width t mt)
      dsimp [weights]; nlinarith only [bound]
    have paid:=Finset.sum_le_sum per
    rw [sum] at paid
    have parts:=Finset.sum_fiberwise_of_maps_to occupied (fun o=>1+paidAge o)
    change (∑t∈D,∑o∈R t,(1+paidAge o))=_ at parts
    rw [parts] at paid
    have sz : (release H p).children=(names H p p) := by simp [release,real,releaseOf]
    rw [sz]
    exact paid.trans (cost.trans_eq (by ring))
  · have no : oldDonorObs H p=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro o oo
      have d := (Finset.mem_filter.mp oo).2
      exact real (d ▸ And.intro o.left.valid (receipt_donor_pop o.left))
    simp [no]

theorem paid_age_budget {q : Nat} (H : Trace κ) (w : H.PaidWidth q) :
    (∑o∈(paidObs H),(1+paidAge o)) ≤ (q+3)^2*H.cost := by
  have parts:=Finset.sum_fiberwise_of_maps_to (s:=(paidObs H)) (t:=Finset.range H.n)
    (g:=fun o=>o.left.donor) (fun o _=>Finset.mem_range.mpr o.left.valid) (fun o=>1+paidAge o)
  rw [←parts]
  have paid := Finset.sum_le_sum (s:=Finset.range H.n) (fun p _=>paid_one_donor_ages H w p)
  rw [←Finset.mul_sum] at paid
  apply paid.trans
  apply Nat.mul_le_mul_left
  have byOwner := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset H.Receipt)
    (Finset.range H.n) (fun e=>e.donor)
  have yes : (Finset.univ : Finset H.Receipt).filter (fun e=>e.donor∈Finset.range H.n) = Finset.univ := by
    ext e; simp [e.valid]
  rw [yes,Finset.card_univ] at byOwner
  have mass := Finset.sum_congr rfl (fun p (mp:p∈Finset.range H.n)=>release_children H (Finset.mem_range.mp mp))
  rw [mass,byOwner]
  exact H.all_receipts_cost.1.trans H.rawPairs_length.le

end
end DequeSplay.Relaxed.Cohort
