module
public import SplayTraversal.Inventory

/-! Row budget on the native historical frames of a 231-avoiding word. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary

theorem visited_nodup {t : BinaryTree Nat} (v : Nat) (bst : t.IsBST) :
    (visited t v).Nodup := by
  induction t with
  | nil => simp [visited]
  | node k l r il ir =>
    rcases Nat.lt_trichotomy v k with lt|eq|gt
    · simp only [visited,lt.ne,ite_false,lt,ite_true,List.nodup_cons]
      exact ⟨fun h=>(Nat.lt_irrefl _) (lt_of_IsBST_left _ _ _ bst (visited_mem h)),il (IsBST_left_of_IsBST bst)⟩
    · subst k; simp [visited]
    · simp only [visited,ne_of_gt gt,ite_false,Nat.not_lt_of_ge gt.le,List.nodup_cons]
      exact ⟨fun h=>(Nat.lt_irrefl _) (gt_of_IsBST_right _ _ _ bst (visited_mem h)),ir (IsBST_right_of_IsBST bst)⟩

variable {m : Nat}
def earlier (w : Fin m→Nat) (i : Fin m) (z : Nat) : Prop := ∃u : Fin m,u < i ∧ w u=z

noncomputable def historyKeys (t : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) : List Nat := by
  classical
  exact (((descend (splaySeq t w i.castSucc) (w i)).2.map Frame.key).filter (fun k=>decide (earlier w i k)))

theorem classified_row {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (i : Fin m) (oldKeys : List Nat)
    (subset : oldKeys.Sublist ((descend (splaySeq t w i.castSucc) (w i)).2.map Frame.key))
    (classed : ∀{z},z∈oldKeys → z<floorKey w i ∨ w i<z ∧ earlier w i z) :
    oldKeys.length ≤ (spineWinners (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+
      (lowRetired (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+2 := by
  classical
  let state:=splaySeq t w i.castSucc
  let fs:=(descend state (w i)).2
  let gs:=groups .R fs
  let cut:=floorKey w i
  let lower:=((gs.flatMap groupKeys).filter (· < cut))
  let high:=(oldKeys.toFinset.filter (fun z=>w i<z))
  have b:=seq_bst bst w i.castSucc
  have h:=seq_member (has i) w i.castSucc
  have physical:=visited_native b h
  have unique:=visited_nodup (w i) b
  rw [physical] at unique
  have uq : (fs.map Frame.key).Nodup := List.nodup_reverse.mp (List.pairwise_append.mp unique).1
  have oldUq : oldKeys.Nodup := uq.sublist subset
  have seen {z : Nat} (mem : z∈oldKeys) : z∈visited state (w i) := by
    rw [physical]
    exact List.mem_append_left _ (List.mem_reverse.mpr (subset.subset mem))
  have cover : oldKeys.toFinset ⊆ lower.toFinset ∪ high := by
    intro z zm
    have mem:=List.mem_toFinset.mp zm
    rcases classed mem with small|⟨large,_⟩
    · apply Finset.mem_union_left
      apply List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,by simpa using small⟩)
      obtain ⟨f,fm,fe⟩:=List.mem_map.mp (subset.subset mem)
      have below : z<w i:=Nat.lt_of_lt_of_le small (floor_le w (le_refl i))
      rw [keys_in_groups]
      exact List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨fm,by simp [lower_is_right (w i) f fm (fe ▸ below)]⟩,fe⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨zm,large⟩)
  have high1 : high.card≤1 := Finset.card_le_one.mpr (by
    intro z zm y ym
    obtain ⟨mk,up⟩:=Finset.mem_filter.mp zm
    obtain ⟨nk,yp⟩:=Finset.mem_filter.mp ym
    have ez:=List.mem_toFinset.mp mk;have ey:=List.mem_toFinset.mp nk
    have may (k : Nat) (high : w i<k) (listed : k∈oldKeys) : earlier w i k := by
      rcases classed listed with small|⟨_,h⟩
      · have := floor_le w (le_refl i);change k<floorKey w i at small;omega
      · exact h
    obtain ⟨u,ui,rfl⟩:=may z up ez
    obtain ⟨v,vi,rfl⟩:=may y yp ey
    exact unique_past_upper w bst has av i ui vi up yp (seen ez) (seen ey))
  have price:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [List.toFinset_card_of_nodup oldUq] at price
  have lowerC:=List.toFinset_card_le lower
  have balance:=low_balance cut gs
  have xing:=crossings_le_one cut gs (smaller_groups_sorted _ b)
  change lower.length=_ at balance
  change oldKeys.length ≤ (lowWinners cut gs).reverse.length+(gs.filterMap (lowLoser cut)).length+2
  rw [List.length_reverse]
  omega

theorem history_row {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    (av : Avoid231 w) (distinct : Function.Injective w) (i : Fin m) :
    (historyKeys t w i).length ≤ (spineWinners (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+
      (lowRetired (splaySeq t w i.castSucc) (w i) (floorKey w i)).length+2 := by
  classical
  apply classified_row w bst has av i _ List.filter_sublist
  intro z zm
  have old : earlier w i z := of_decide_eq_true (List.mem_filter.mp zm).2
  obtain ⟨u,ui,e⟩:=old
  subst z
  rcases Nat.lt_trichotomy (w u) (w i) with lt|eq|gt
  · exact .inl (old_below_floor av distinct ui lt)
  · exact False.elim ((ne_of_lt ui) (distinct eq))
  · exact .inr ⟨gt,u,ui,rfl⟩

def nextPrice (d : Fin m→Nat) (i : Fin m) : Nat :=
  if h : i.val+1 < m then d ⟨i.val+1,h⟩ else 0

theorem shift_sum (d : Fin m→Nat) : (∑i,nextPrice d i)≤∑i,d i := by
  cases m with
  | zero => simp
  | succ m =>
    have good (i : Fin m) : nextPrice d i.castSucc=d i.succ := by simp [nextPrice,i.isLt]; rfl
    have end_ : nextPrice d (Fin.last m)=0 := by simp [nextPrice]
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (f:=d),end_]
    simp_rw [good]
    omega

#print axioms history_row
end SplayTraversal.Physical
