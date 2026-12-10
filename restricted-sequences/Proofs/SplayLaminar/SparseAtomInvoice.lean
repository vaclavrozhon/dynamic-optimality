import SplayLaminar.SparseAtomCuts
import SplayLaminar.SparseNear
import SplayLaminar.SparseMarkedCost

/-! The atom ledger has one positive-row charge per occupied color and
one actual wall receipt per physical incidence. Near rows only bill the
color of their actual query. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

def liveNames (c : Nat) (i : Fin E.dates) := (E.names i).filter (fun y=>E.atom y=c)
def occupied (c : Nat) (i : Fin E.dates) := if (E.liveNames c i).Nonempty then 1 else 0
def toll (c : Nat) (i : Fin E.dates) := 7*E.occupied c i+
  (∑y∈E.liveNames c i,E.fee (i.val,y))+(if E.atom (E.word i)=c then E.ownBill i+5 else 0)
def population (c : Nat) := (E.initial.toKeyList.filter (fun y=>decide (E.atom y=c))).length
def budget (c : Nat) := 4*E.population c + ∑i : Fin E.dates,E.toll c i

theorem mem_live {i : Fin E.dates} {c y : Nat} : y∈E.liveNames c i ↔
    y∈E.skeleton.sparseHits E.initial i ∧ E.Alive c i.val y := by
  change y∈(E.names i).filter _ ↔ _
  rw [mem_filter]
  change (y∈(E.skeleton.componentHits E.initial i).toFinset ∧ E.atom y=c) ↔ _
  rw [List.mem_toFinset,E.skeleton.componentHits_mem]
  exact ⟨fun ⟨⟨hit,on⟩,col⟩=>⟨hit,col ▸ E.live_current i y on⟩,
    fun ⟨hit,a⟩=>⟨⟨hit,E.true_hit_of_live a hit⟩,a.1⟩⟩

theorem pay_far (c : Nat) (i : Fin E.dates) {lo hi : Nat}
    (includeKeys : ∀y∈rowHits E.initial E.word i lo hi,y∈E.liveNames c i) :
    7*positive E.initial E.word i lo hi+(localReceipts E.initial E.word i lo hi).card≤E.toll c i := by
  have bound:=E.receipts_le i lo hi (E.liveNames c i) includeKeys
  have non : positive E.initial E.word i lo hi≤E.occupied c i:=by
    unfold positive occupied
    split
    · exact Nat.zero_le _
    · rename_i notEmpty
      obtain ⟨x,xm⟩:=List.exists_mem_of_ne_nil _ notEmpty
      rw [ite_eq_left ⟨x,includeKeys x xm⟩]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ non) bound).trans (Nat.le_add_right _ _)

theorem pay_near {c : Nat} {i : Fin E.dates} (own : E.atom (E.word i)=c) :
    E.ownBill i+5≤E.toll c i := by
  unfold toll
  rw [ite_eq_left own]
  exact Nat.le_add_left .. 

theorem live_hits {c l h : Nat} {i : Fin E.dates}
    (exactly : ∀y,y∈rowHits E.initial E.word i l h ↔ y∈E.liveNames c i) :
    (rowHits E.initial E.word i l h).length=(E.liveNames c i).card := by
  have unique:=visited_nodup (E.word i) (seq_bst E.initialBST E.word i.castSucc)
  have uq : (rowHits E.initial E.word i l h).Nodup:=unique.filter _
  rw [←List.toFinset_card_of_nodup uq]
  exact congrArg Finset.card (Finset.ext (fun y=>List.mem_toFinset.trans (exactly y)))

theorem population_cap {c l h : Nat} (all : ∀y∈E.initial,l≤y→y≤h→E.atom y=c) :
    (E.initial.toKeyList.filter (inRange l h)).length≤E.population c := by
  have uniq:=((IsBST_iff_toKeyList_sorted _).1 E.initialBST).imp (fun h=>ne_of_lt h)
  unfold population
  rw [←List.toFinset_card_of_nodup (uniq.filter _),←List.toFinset_card_of_nodup (uniq.filter _)]
  apply card_le_card
  intro y mem
  obtain ⟨ym,ok⟩:=List.mem_filter.1 (List.mem_toFinset.1 mem)
  have within : l≤y ∧ y≤h:=by simpa [inRange] using ok
  exact List.mem_toFinset.2 (List.mem_filter.2 ⟨ym,decide_eq_true (all _ (mem_iff_mem_toKeyList.2 ym) within.1 within.2)⟩)

theorem spend {c l h : Nat} (A : Finset (Fin E.dates)) (all : ∀y∈E.initial,l≤y→y≤h→E.atom y=c) :
    4*(E.initial.toKeyList.filter (inRange l h)).length + (∑i∈A,E.toll c i)≤E.budget c :=
  Nat.add_le_add (Nat.mul_le_mul_left 4 (E.population_cap all)) (sum_le_sum_of_subset (subset_univ _))

#print axioms pay_far
#print axioms live_hits
end
end SplayLaminar.Preorder.PartialExecution
