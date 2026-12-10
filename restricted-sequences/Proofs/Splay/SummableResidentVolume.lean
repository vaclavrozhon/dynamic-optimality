import Splay.SummableLag
import Splay.RelaxedCohortObserve

/-! Simultaneous physical cohort populations, even on positive rows on
which every member of a particular visible cohort survives. -/
namespace DequeSplay.Relaxed.Trace.Summable
open Finset Forest
noncomputable section
open Classical
variable {κ : Nat}

def liveResidents (H : Trace κ) (p t : Nat) : Finset Nat :=
  (H.atTime t).roots.toFinset.filter (fun z=>H.pairs t≠[] ∧
    ∃e : H.Receipt,e.donor=p ∧ e.target=z ∧ e.residentAt t)

theorem live_member {H : Trace κ} {p t z : Nat} :
    z∈liveResidents H p t ↔ z∈(H.atTime t).roots ∧ H.pairs t≠[] ∧
    ∃e : H.Receipt,e.donor=p ∧ e.target=z ∧ e.residentAt t := by simp [liveResidents]

theorem live_row (H : Trace κ) (t : Nat) :
    (∑p∈range H.n,(liveResidents H p t).card) ≤ paidRowsize H t := by
  have apart : (↑(range H.n) : Set Nat).PairwiseDisjoint (fun p=>liveResidents H p t) := by
    intro a _ b _ ab
    apply Finset.disjoint_left.mpr
    intro z za zb
    obtain ⟨_,_,e,ed,ez,er⟩:=live_member.mp za
    obtain ⟨_,_,f,fd,fz,fr⟩:=live_member.mp zb
    exact ab (ed.symm.trans ((e.resident_donor_unique f (ez.trans fz.symm) er fr).trans fd))
  rw [←Finset.card_biUnion apart]
  by_cases empty : H.pairs t=[]
  · have no : (range H.n).biUnion (fun p=>liveResidents H p t)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z zm
      obtain ⟨p,_,mem⟩:=Finset.mem_biUnion.mp zm
      exact (live_member.mp mem).2.1 empty
    simp [paidRowsize,empty,no]
  · have sub : (range H.n).biUnion (fun p=>liveResidents H p t) ⊆ (H.atTime t).roots.toFinset := by
      intro z zm
      obtain ⟨p,_,mem⟩:=Finset.mem_biUnion.mp zm
      exact List.mem_toFinset.mpr (live_member.mp mem).1
    simpa [paidRowsize,empty] using (Finset.card_le_card sub).trans (List.toFinset_card_le _)

def residentVolume (H : Trace κ) (p : Nat) := ∑t∈range H.n,(liveResidents H p t).card

theorem resident_volume (H : Trace κ) :
    (∑p∈range H.n,residentVolume H p) ≤ volume H := by
  unfold residentVolume volume
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun t _=>live_row H t)

theorem visible_billed {H : Trace κ} {p t : Nat}
    (F : Cohort.Follow H (p+1) (Cohort.names H p p)) (pt : p<t) (valid : t<H.n)
    (active : Cohort.Active H t (F.members t)) (paid : H.pairs t≠[]) :
    (F.members t).length ≤ (liveResidents H p t).card := by
  have part:=((F.next t pt valid).of_active active.1 active.2).1
  obtain ⟨pre,post,path⟩:=part
  have sorted := (F.placed t pt valid.le).sorted (H.ordered t valid.le)
  have sub : (F.members t).toFinset⊆liveResidents H p t := by
    intro z zm
    have mem:=List.mem_toFinset.mp zm
    exact live_member.mpr ⟨by simp [path,mem],paid,F.resident_receipt pt valid.le mem⟩
  simpa [List.toFinset_card_of_nodup (sorted.imp (fun h=>Nat.ne_of_lt h))] using Finset.card_le_card sub

#print axioms resident_volume
#print axioms visible_billed
end
end DequeSplay.Relaxed.Trace.Summable
