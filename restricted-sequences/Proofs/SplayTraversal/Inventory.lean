module
public import SplayTraversal.FutureFloor

/-! Retirements of individual physical keys. All losses of wholly low
pairs and all terminal low winners share a single population budget. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary

def billedGroup (c : Nat) (shut : Bool) : Group Nat → List Nat
  | .single a _ => if shut ∧ a<c then [a] else []
  | .paired a _ b _ => (if shut ∧ a<c then [a] else []) ++ (if a<c ∧ b<c then [b] else [])

def billedList (gs : List (Group Nat)) (c : Nat) (shut : Bool) :=
  gs.flatMap (billedGroup c shut)

private theorem billed_sub (g : Group Nat) (c : Nat) (shut : Bool) :
    (billedGroup c shut g).Sublist (groupKeys g) := by
  cases g with
  | single a u => cases shut <;> by_cases ha : a<c <;> simp [billedGroup,groupKeys,ha]
  | paired a u b v =>
    cases shut <;> by_cases ha : a<c <;> by_cases hb : b<c <;> simp [billedGroup,groupKeys,ha,hb]

theorem billed_sublist (gs : List (Group Nat)) (c : Nat) (shut : Bool) :
    (billedList gs c shut).Sublist (gs.flatMap groupKeys) := by
  induction gs with
  | nil => exact .slnil
  | cons g gs ih => exact (billed_sub g c shut).append ih

theorem billed_length (gs : List (Group Nat)) (c : Nat) (shut : Bool) :
    (billedList gs c shut).length=(gs.filterMap (lowLoser c)).length+
      (if shut then (lowWinners c gs).length else 0) := by
  induction gs with
  | nil => cases shut <;> rfl
  | cons g gs ih =>
    cases g with
    | single a u =>
      cases shut <;> by_cases ha : a<c <;> simp [billedList,billedGroup,List.filterMap_cons,lowLoser,lowWinners,Group.winner,ha] at ih ⊢ <;> omega
    | paired a u b v =>
      cases shut <;> by_cases ha : a<c <;> by_cases hb : b<c <;>
        simp [billedList,billedGroup,List.filterMap_cons,lowLoser,lowWinners,Group.winner,ha,hb] at ih ⊢ <;> omega

theorem billed_cases {z c : Nat} {shut : Bool} {gs : List (Group Nat)}
    (mem : z∈billedList gs c shut) :
    z∈gs.filterMap (lowLoser c) ∨ shut=true ∧ z∈lowWinners c gs := by
  obtain ⟨g,gm,actual⟩:=List.mem_flatMap.mp mem
  have b (a : Nat) (good : z=a ∧ a<c) (same : g.winner=a) (h : shut=true) :
      shut=true ∧ z∈lowWinners c gs :=
    ⟨h,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g,gm,same.trans good.1.symm⟩,by simpa [good.1] using good.2⟩⟩
  cases g with
  | single a u =>
    by_cases h : shut=true ∧ a<c
    · simp [billedGroup,h] at actual
      exact .inr (b a ⟨actual,h.2⟩ rfl h.1)
    · simp [billedGroup,h] at actual
  | paired a u y v =>
    change z∈((if shut=true ∧ a<c then [a] else []) ++ (if a<c ∧ y<c then [y] else [])) at actual
    rcases List.mem_append.mp actual with win|loss
    · split at win
      next good => exact .inr (b a ⟨List.mem_singleton.mp win,good.2⟩ rfl good.1)
      next => simp at win
    · split at loss
      next low =>
        obtain rfl:=List.mem_singleton.mp loss
        exact .inl (List.mem_filterMap.mpr ⟨_,gm,by simp [lowLoser,low]⟩)
      next => simp at loss

variable {m : Nat}
noncomputable def billAt (t : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) :=
  let gs:=groups .R (descend (splaySeq t w i.castSucc) (w i)).2
  billedList gs (floorKey w i) (Classical.propDecidable (Closed w i) |> @decide (Closed w i))

private theorem at_test (w : Fin m→Nat) (i : Fin m) :
    (Classical.propDecidable (Closed w i) |> @decide (Closed w i))=true ↔ Closed w i := by simp

theorem bill_nodup {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (i : Fin m) :
    (billAt t w i).Nodup := by
  have descending:=smaller_groups_sorted (w i) (seq_bst bst w i.castSucc)
  have unique:=descending.imp (fun h=>Nat.ne_of_gt h)
  exact unique.sublist (billed_sublist _ _ _)

theorem bill_seen {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    {i : Fin m} {z : Nat} (bill : z∈billAt t w i) : z∈visited (splaySeq t w i.castSucc) (w i) := by
  have all := (billed_sublist _ _ _).subset bill
  rw [keys_in_groups] at all
  obtain ⟨f,live,eq⟩:=List.mem_map.mp all
  have fm:=(List.mem_filter.mp live).1
  rw [visited_native (seq_bst bst _ _) (seq_member (has i) _ _)]
  exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨f,fm,eq⟩))

theorem bill_final {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    {i j : Fin m} (ij : i < j) {z : Nat} (bill : z∈billAt t w i) :
    z∉visited (splaySeq t w j.castSucc) (w j) := by
  rcases billed_cases bill with lost|⟨shut,win⟩
  · exact retirement_final w bst has ij lost (fun _ h=>floor_le w h.le)
  · exact closed_final w bst has ij ((at_test w i).mp shut) (List.mem_reverse.mpr win)

theorem inventory_on {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (S : Finset Nat) (funded : ∀i : Fin m,∀z∈billAt t w i,z∈S) :
    (∑i : Fin m,(billAt t w i).length) ≤ S.card := by
  classical
  let bags (i : Fin m):=(billAt t w i).toFinset
  have size (i) : (bags i).card=(billAt t w i).length := List.toFinset_card_of_nodup (bill_nodup w bst i)
  have apart : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint bags := by
    intro i _ j _ neq
    apply Finset.disjoint_left.mpr
    intro z zi zj
    have mi:=List.mem_toFinset.mp zi
    have mj:=List.mem_toFinset.mp zj
    rcases lt_or_gt_of_ne neq with ij|ji
    · exact bill_final w bst has ij mi (bill_seen w bst has mj)
    · exact bill_final w bst has ji mj (bill_seen w bst has mi)
  have sub : (Finset.univ.biUnion bags)⊆S := by
    intro z zm
    obtain ⟨i,_,bi⟩:=Finset.mem_biUnion.mp zm
    exact funded i z (List.mem_toFinset.mp bi)
  simp_rw [←size]
  exact (Finset.card_biUnion apart) ▸ Finset.card_le_card sub

theorem inventory {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t) :
    (∑i : Fin m,(billAt t w i).length) ≤ t.num_nodes := by
  have result:=inventory_on w bst has t.toKeyList.toFinset (by
    intro i z billed
    have mem:=mem_iff_mem_toKeyList.mp (visited_mem (bill_seen w bst has billed))
    rw [seq_keys] at mem
    exact List.mem_toFinset.mpr mem)
  rw [num_nodes_eq_length_toKeyList]
  exact result.trans (List.toFinset_card_le _)

#print axioms inventory
end SplayTraversal.Physical
