module
public import SplayTraversal.ActualComponents
public import SplayTraversal.StaticFootprint

/-! Uniform exterior cost using only the lower ranks on static paths to
the word in its original tree. A cap may be the last requested rank. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {m : Nat}

private theorem billed_low {c z : Nat} {shut : Bool} {g : Group Nat}
    (mem : z∈billedGroup c shut g) : z<c := by
  cases g with
  | single a u =>
    by_cases h : shut=true ∧ a<c
    · have eq : z=a := by simpa [billedGroup,h] using mem
      exact eq ▸ h.2
    · simp [billedGroup,h] at mem
  | paired a u y v =>
    by_cases h : shut=true ∧ a<c <;> by_cases k : a<c ∧ y<c <;>
      simp [billedGroup,h,k] at mem <;> aesop

theorem bill_below {t : BinaryTree Nat} {w : Fin m→Nat} {i : Fin m} {z : Nat}
    (h : z∈billAt t w i) : z<floorKey w i := by
  unfold billAt billedList at h
  obtain ⟨g,_,gb⟩:=List.mem_flatMap.mp h
  exact billed_low gb

def staticSupport [LinearOrder α] (t : BinaryTree α) (w : Fin m→α) : Finset α :=
  Finset.univ.biUnion (fun i=>(visited t (w i)).toFinset)

def lowerSupport (t : BinaryTree Nat) (w : Fin m→Nat) (cap : Nat) : Finset Nat :=
  (staticSupport t w).filter (· < cap)

theorem supported_inventory {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (cap : Nat) (ceiling : ∀i,floorKey w i≤cap) :
    (∑i : Fin m,(billAt t w i).length) ≤ (lowerSupport t w cap).card := by
  apply inventory_on w bst has
  intro i z bill
  set lastDate := Fin.last m
  have seen := (static_footprint w bst has 0 lastDate z).mp
    ⟨i,Nat.zero_le _,i.isLt,bill_seen w bst has bill⟩
  obtain ⟨j,_,_,hit⟩:=seen
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hit⟩,
    (bill_below bill).trans_le (ceiling i)⟩

theorem supported_exterior {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) (cap : Nat) (ceiling : ∀i,floorKey w i≤cap) :
    (∑i : Fin m,(outsideKeys t w i).length) ≤ 3*(lowerSupport t w cap).card+4*m := by
  have bill:=aggregate_invoice w bst has av distinct _ (outside_row w bst has av distinct)
  have bound:=supported_inventory w bst has cap ceiling
  omega

theorem last_exterior {t : BinaryTree Nat} (w : Fin (m+1)→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) :
    (∑i : Fin (m+1),(outsideKeys t w i).length) ≤ 3*(lowerSupport t w (w (Fin.last m))).card+4*(m+1) :=
  supported_exterior w bst has av distinct _ (fun i=>floor_le w (Fin.le_last i))

#print axioms last_exterior
end SplayTraversal.Physical
