module
public import SplayLaminar.FreshCost
public import SplayLaminar.Gaps
import Mathlib.Tactic

/-! Route the occupied atom/date cells of fresh physical visits into the
active fork hull. There are at most two exceptions per genuine row. -/
@[expose] public section
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree Finset Classical
noncomputable section
variable (H : Execution)

def contacts (D K : Finset Nat) := ∑t∈K,((H.freshNames t).image (color D)).card

theorem true_forks {R : Finset Nat} : ∀d∈H.forkNames R,d∈H.input := by
  intro d dm
  obtain ⟨q,qm,_,key⟩ := H.forkNames_iff.1 dm
  exact key ▸ request_in qm

theorem contacts_le (D K : Finset Nat) (fee : Nat×Nat→Nat)
    (subset : K⊆H.allRows) (real : ∀d∈D,d∈H.input) :
    H.contacts D K≤(H.scene D fee).account.cost+2*K.card := by
  let S := H.scene D fee
  let rows := fun t:Nat=>(H.freshNames t).image (color D)
  have each (t : Nat) (tm : t∈K) : (rows t).card≤(S.fine.filter (fun z=>z.1=t)).card+2 := by
    have ht : t<H.dates := mem_range.1 (subset tm)
    let B := hull D (H.row t)
    have outside := outside_two H.inputBST (H.row_mem ht) (H.freshNames t) D
      (fun x xm=>(H.mem_fresh ht |>.1 xm).2) real
    have part : ((rows t).filter B.Has).card≤(S.fine.filter (fun z=>z.1=t)).card := by
      apply card_le_card_of_injOn (fun i:Nat=>(t,i))
      · intro i im
        obtain ⟨irm,ib⟩ := mem_filter.1 im
        obtain ⟨x,xm,rfl⟩ := mem_image.1 irm
        have hit := (H.mem_fresh ht).1 xm
        have pos : (forks D (H.row t)).Nonempty := by
          by_contra bad
          have eq : B.hi=0 := by simp [B,hull,bad]
          have upper := ib.2
          omega
        have raw : (t,x)∈S.occupied := mem_filter.2 ⟨H.mem_sites.2 ⟨ht,hit.1⟩,
          B,H.mem_active.2 ⟨⟨ht,pos⟩,rfl⟩,ib⟩
        exact mem_filter.2 ⟨mem_image.2 ⟨_,raw,rfl⟩,rfl⟩
      · exact fun _ _ _ _ eq=>congrArg Prod.snd eq
    have halves := Finset.card_filter_add_card_filter_not (s:=rows t) (p:=B.Has)
    change ((rows t).filter (fun x=>¬B.Has x)).card≤2 at outside
    omega
  have all := sum_le_sum each
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at all
  rw [sum_card_fiberwise_eq_card_filter S.fine K Prod.fst] at all
  exact all.trans (Nat.add_le_add (card_filter_le _ _) (Nat.mul_comm _ _).le)

theorem expand_via_atoms (R : Finset Nat) (a : Nat)
    (estimate : H.visitVolume R≤2^a*(H.dates+H.historical (H.rowsOf R)+
      H.contacts (H.forkNames R) (H.rowsOf R))) :
    H.visitVolume R≤2^(a+1)*(H.dates+(H.rowsOf R).card+H.historical (H.rowsOf R)+
      (H.subsetScene R).account.cost) := by
  have inv := H.contacts_le (H.forkNames R) (H.rowsOf R) H.physicalFee (filter_subset _ _) H.true_forks
  change H.contacts _ _≤(H.subsetScene R).account.cost+_ at inv
  have bill : H.dates+H.historical (H.rowsOf R)+H.contacts (H.forkNames R) (H.rowsOf R)≤
      2*(H.dates+(H.rowsOf R).card+H.historical (H.rowsOf R)+(H.subsetScene R).account.cost) := by omega
  apply estimate.trans
  rw [pow_succ,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ bill

#print axioms contacts_le
#print axioms expand_via_atoms
end
end SplayLaminar.Preorder.Execution
