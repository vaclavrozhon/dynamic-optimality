import SplayTraversal.WeakContacts
import SplayTraversal.PostorderRecordCore
import SplayTraversal.MixedLedgerSum

/-! A right-side visit below a previously requested maximum has a next
left-side visit to the same original key, or is the final visit to that key. -/
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary Finset
open SplayLaminar.Preorder (key_splay)
noncomputable section
attribute [local instance] Classical.propDecidable

def Avoid312 {α : Type} [LinearOrder α] {m : Nat} (w : Fin m→α) : Prop :=
  ∀i j k : Fin m, i<j → j<k → w j<w k → ¬w k<w i

namespace Postorder
variable {m : Nat}

def Covered (w : Fin m→Nat) (i : Fin m) (y : Nat) : Prop := ∃ u : Fin m, u < i ∧ y ≤ w u

def lower (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) : Finset Nat :=
  (Mixed.path T w i).toFinset.filter fun y=>y<w i
def coveredUpper (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) : Finset Nat :=
  (Mixed.path T w i).toFinset.filter fun y=>w i<y ∧ Covered w i y
def exposedUpper (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) : Finset Nat :=
  (Mixed.path T w i).toFinset.filter fun y=>w i<y ∧ ¬Covered w i y

private theorem contact_above {E : Weak.Run m} {i j : Fin m} {y : Nat} (c : E.Contact i j y)
    (up : E.word i<y) : E.word i < E.word j := by
  have bst := seq_bst E.bst E.word i.castSucc
  have has := seq_member (E.present i) E.word i.castSucc
  let S:=splay (E.state i) (E.word i)
  have tail:=Record.fresh_tail (E.state i) bst has
  have present : y∈S := (key_splay ..).2 (visited_mem c.first)
  obtain ⟨l,r,sub⟩ := exists_original_branch ((tail.names y present).1 up)
  have current := c.holds (nested_subtree sub tail.whole) j.castSucc c.lt le_rfl
  have inside := (hit_root_iff (seq_bst E.bst _ _) (seq_member (E.present j) _ _) current).1 c.second
  exact (tail.names _ ((key_splay ..).2 (seq_member (E.present j) E.word i.castSucc))).2 (sub.key_mem inside)

theorem return_to_left {E : Weak.Run m} {i j : Fin m} {y : Nat} (c : E.Contact i j y)
    (av : Avoid312 E.word) (inj : Function.Injective E.word) (up : E.word i<y)
    (covered : Covered E.word i y) : y<E.word j := by
  obtain ⟨u,ui,bound⟩:=covered
  have less := contact_above c up
  have order := le_of_not_gt (av u i j ui c.lt less)
  have distinct := inj.ne (ui.trans c.lt).ne
  exact bound.trans_lt (lt_of_le_of_ne order distinct)

private theorem first_later (E : Weak.Run m) {i : Fin m} {y : Nat}
    (hit : E.seen i y) (later : ∃j : Fin m,i<j ∧ E.seen j y) : ∃j : Fin m,E.Contact i j y := by
  let S:=univ.filter (fun j : Fin m=>i<j ∧ E.seen j y)
  have existsKey : S.Nonempty := by
    obtain ⟨j,h⟩ := later
    exact ⟨j,mem_filter.2 ⟨mem_univ _,h⟩⟩
  let j:=S.min' existsKey
  have reaches := (mem_filter.1 (show j∈S from min'_mem ..)).2
  refine ⟨j,reaches.1,hit,reaches.2,?_⟩
  intro k ik kj seen
  exact kj.not_ge (min'_le _ _ (mem_filter.2 ⟨mem_univ _,ik,seen⟩))

theorem upper_returns (T : BinaryTree Nat) (w : Fin m→Nat) (bst : T.IsBST) (has : ∀i,w i∈T)
    (av : Avoid312 w) (inj : Function.Injective w) :
    ∑i,(coveredUpper T w i).card ≤ (∑i,(lower T w i).card)+(Mixed.names T w).card := by
  let E:Weak.Run m:=⟨T,w,bst,has⟩
  let keep := fun i=>coveredUpper T w i \ Mixed.terminal T w i
  have follows (i : Fin m) (y : Nat) (selected : y∈keep i) :
      ∃j : Fin m,E.Contact i j y ∧ y∈lower T w j := by
    obtain ⟨cell,live⟩ := mem_sdiff.1 selected
    obtain ⟨hit,up,cov⟩ := mem_filter.1 cell
    have later : ∃j : Fin m,i<j ∧ E.seen j y := by
      by_contra! none
      exact live (mem_filter.2 ⟨hit,fun j ij=>none j ij⟩)
    obtain ⟨j,c⟩ := first_later E (List.mem_toFinset.1 hit) later
    exact ⟨j,c,mem_filter.2 ⟨List.mem_toFinset.2 c.second,return_to_left c av inj up cov⟩⟩
  let next (i : Fin m) (y : Nat) := if h:y∈keep i then (follows i y h).choose else i
  have spec (i : Fin m) (y : Nat) (h:y∈keep i) :
      E.Contact i (next i y) y ∧ y∈lower T w (next i y) := by
    simpa [next,h] using (follows i y h).choose_spec
  let map (z : Sigma (fun _:Fin m=>Nat)) : Sigma (fun _:Fin m=>Nat) := ⟨next z.1 z.2,z.2⟩
  let S:=univ.sigma keep
  let U:=univ.sigma (lower T w)
  have inside : ∀p∈S,map p∈U := by
    intro p pm
    exact mem_sigma.2 ⟨mem_univ _,(spec p.1 p.2 (mem_sigma.1 pm).2).2⟩
  have unique : Set.InjOn map (S : Set (Sigma (fun _:Fin m=>Nat))) := by
    rintro ⟨i,y⟩ im ⟨k,z⟩ km eq
    have name : y=z := congrArg (fun p : Sigma (fun _:Fin m=>Nat) => (p.2 : Nat)) eq
    subst z
    have date : next i y=next k y := congrArg Sigma.fst eq
    have a := (spec i y (mem_sigma.1 im).2).1
    have b := (spec k y (mem_sigma.1 km).2).1
    rw [←date] at b
    rcases lt_trichotomy i k with ik|ik|ki
    · exact False.elim (a.missed k ik b.lt b.first)
    · subst k; rfl
    · exact False.elim (b.missed i ki a.lt a.first)
  have subtotal := card_le_card_of_injOn map inside unique
  simp only [S,U,card_sigma] at subtotal
  have row (i : Fin m) : (coveredUpper T w i).card ≤ (keep i).card+(Mixed.terminal T w i).card := by
    have both:=card_sdiff_add_card_inter (coveredUpper T w i) (Mixed.terminal T w i)
    have small:=card_le_card (inter_subset_right (s₁:=coveredUpper T w i) (s₂:=Mixed.terminal T w i))
    dsimp only [keep]
    omega
  have total:=sum_le_sum (s:=univ) (fun i _=>row i)
  rw [sum_add_distrib] at total
  have ends:=Mixed.terminal_sum T w
  omega

theorem visit_reduction (T : BinaryTree Nat) (w : Fin m→Nat) (bst : T.IsBST) (has : ∀i,w i∈T)
    (av : Avoid312 w) (inj : Function.Injective w) :
    (∑i,(Mixed.path T w i).length) ≤ m + 2*(∑i,(lower T w i).card) +
      (∑i,(exposedUpper T w i).card) + (Mixed.names T w).card := by
  have row (i : Fin m) : (Mixed.path T w i).length ≤
      1+(lower T w i).card+(coveredUpper T w i).card+(exposedUpper T w i).card := by
    have sub : (Mixed.path T w i).toFinset ⊆ (({w i}∪lower T w i)∪coveredUpper T w i)∪exposedUpper T w i := by
      intro y ym
      rcases lt_trichotomy y (w i) with less|rfl|more
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ym,less⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_singleton_self _)))
      · by_cases c:Covered w i y
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ym,more,c⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨ym,more,c⟩)
    have measured := card_le_card sub
    rw [List.toFinset_card_of_nodup (visited_nodup _ (seq_bst bst _ _))] at measured
    exact measured.trans ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_right (by simpa using card_union_le {w i} (lower T w i)) _)) _))
  have perRow := sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at perRow
  have covered:=upper_returns T w bst has av inj
  omega

end Postorder
end
end SplayTraversal.Physical
#print axioms SplayTraversal.Physical.Postorder.visit_reduction
