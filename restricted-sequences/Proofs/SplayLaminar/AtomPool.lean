module
public import SplayLaminar.AtomInvoice
public import SplayLaminar.RetireGroups
import Mathlib.Tactic

/-! Disjoint physical costs for the atom expansion. All three supplemental
budgets, for prior partners, prior frames on own rows, and passive
retirements, are paid at most once in each of their respective roles. -/
@[expose] public section
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree Finset Classical
noncomputable section
variable (H : Execution)
def atoms (D : Finset Nat) := range (2*D.card+1)
def atomSize (D : Finset Nat) (c : Nat) := (H.allNames.filter (fun x=>color D x=c)).card
def atomCost (D K : Finset Nat) (c : Nat) :=
  ∑t∈K,((H.freshNames t).filter (fun x=>color D x=c)).card
def atomDates (D K : Finset Nat) (c : Nat) :=
  (K.filter (fun t=>c∈(H.freshNames t).image (color D))).card
def ownRows (D K : Finset Nat) (c : Nat) := K.filter (fun t=>color D (H.row t).key=c)
def rawOn (K : Finset Nat) := H.sites.filter (fun z=>z.1∈K)
def atomPartners (D K : Finset Nat) (c : Nat) :=
  ∑z∈(H.rawOn K).filter (fun z=>color D z.2=c),H.physicalFee z
def atomRetirements (D R : Finset Nat) (c : Nat) :=
  ∑t∈H.ownRows D (H.rowsOf R) c,(H.discarded R t).card
def atomHistory (D K : Finset Nat) (c : Nat) := H.historical (H.ownRows D K c)

theorem atom_sizes (D : Finset Nat) : (∑c∈atoms D,H.atomSize D c)≤H.dates := by
  unfold atomSize
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans H.all_names_size

theorem atom_costs (D K : Finset Nat) :
    (∑c∈atoms D,H.atomCost D K c)=∑t∈K,(H.freshNames t).card := by
  unfold atomCost
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_card_fiberwise_eq_card_filter]
  unfold atoms
  rw [filter_eq_self.2 (fun x _=>mem_range.2 (color_live D x))]

theorem atom_dates (D K : Finset Nat) : (∑c∈atoms D,H.atomDates D K c)=H.contacts D K := by
  simp only [atomDates,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  let F := (H.freshNames t).image (color D)
  have sub : F⊆atoms D := by
    intro i im;obtain ⟨x,_,rfl⟩:=mem_image.1 im
    exact mem_range.2 (color_live _ _)
  change (∑c∈atoms D,if c∈F then 1 else 0)=F.card
  rw [←card_filter]
  exact congrArg Finset.card (by ext x;simp only [mem_filter];exact and_iff_right_of_imp (fun hx=>sub hx))

theorem atom_history (D K : Finset Nat) : (∑c∈atoms D,H.atomHistory D K c)=H.historical K :=
  sum_fiberwise_of_maps_to (fun t _=>mem_range.2 (color_live D (H.row t).key)) _

theorem atom_drops (D R : Finset Nat) : (∑c∈atoms D,H.atomRetirements D R c)≤H.dates := by
  have exactCount : (∑c∈atoms D,H.atomRetirements D R c)=
      ∑t∈H.rowsOf R,(H.discarded R t).card :=
    sum_fiberwise_of_maps_to (fun t _=>mem_range.2 (color_live D (H.row t).key)) _
  exact exactCount.le.trans (H.discarded_total R)

theorem atom_partners (D K : Finset Nat) : (∑c∈atoms D,H.atomPartners D K c)≤H.historical K := by
  have regroup : (∑c∈atoms D,H.atomPartners D K c)=∑z∈H.rawOn K,H.physicalFee z :=
    sum_fiberwise_of_maps_to (fun z _=>mem_range.2 (color_live D z.2)) _
  rw [regroup,←sum_fiberwise_of_maps_to (s:=H.rawOn K) (t:=K) (g:=Prod.fst)
    (fun _ zm=>(mem_filter.1 zm).2) H.physicalFee]
  apply sum_le_sum
  intro t _
  let A := (H.rawOn K).filter (fun z=>z.1=t)
  have eq : (∑z∈A,H.physicalFee z)=
      ∑x∈A.image Prod.snd,pairFee (fun y=>decide (H.old t y)) x (H.frames t) := by
    rw [sum_image]
    · apply sum_congr rfl
      intro z zm
      simp only [physicalFee,(mem_filter.1 zm).2]
    · intro a am b bm e
      exact Prod.ext ((mem_filter.1 am).2.trans (mem_filter.1 bm).2.symm) e
  exact eq.le.trans (pairFee_bound _ _ _)

theorem sum_atom_bounds (R : Finset Nat) (a : Nat)
    (localWork : ∀c∈atoms (H.forkNames R),H.atomCost (H.forkNames R) (H.rowsOf R) c≤
      2^a*(H.atomSize (H.forkNames R) c+H.atomDates (H.forkNames R) (H.rowsOf R) c+
      H.atomPartners (H.forkNames R) (H.rowsOf R) c+
      H.atomHistory (H.forkNames R) (H.rowsOf R) c+H.atomRetirements (H.forkNames R) R c)) :
    H.visitVolume R ≤ 2^(a+2)*(H.dates+H.historical (H.rowsOf R)+
      H.contacts (H.forkNames R) (H.rowsOf R)) := by
  let D := H.forkNames R
  let K := H.rowsOf R
  have sum := sum_le_sum localWork
  simp only [←Finset.mul_sum,sum_add_distrib,H.atom_costs,H.atom_dates,H.atom_history] at sum
  have sizes := H.atom_sizes D
  have parts := H.atom_partners D K
  have drops := H.atom_drops D R
  change (∑t∈K,(H.freshNames t).card)≤2^a*((∑c∈atoms D,H.atomSize D c)+H.contacts D K+
    (∑c∈atoms D,H.atomPartners D K c)+H.historical K+(∑c∈atoms D,H.atomRetirements D R c)) at sum
  have bill : (∑c∈atoms D,H.atomSize D c)+H.contacts D K+
    (∑c∈atoms D,H.atomPartners D K c)+H.historical K+(∑c∈atoms D,H.atomRetirements D R c)≤
    2*(H.dates+H.historical K+H.contacts D K) := by omega
  have all := sum.trans (Nat.mul_le_mul_left (2^a) bill)
  have one := Nat.one_le_two_pow (n:=a)
  have extra : H.historical K≤2^a*(H.dates+H.historical K+H.contacts D K) :=
    (by omega : H.historical K≤H.dates+H.historical K+H.contacts D K).trans
      (by simpa using Nat.mul_le_mul_right (H.dates+H.historical K+H.contacts D K) one)
  change H.rowCost K≤2^(a+2)*(H.dates+H.historical K+H.contacts D K)
  rw [H.split_cost (K:=K) (filter_subset _ _),pow_add]
  nlinarith

#print axioms sum_atom_bounds
end
end SplayLaminar.Preorder.Execution
