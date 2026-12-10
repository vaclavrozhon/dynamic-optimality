import SplayTraversal.PostorderFracture
import SplayTraversal.PostorderOldGeometry

/-! On a sparse dictionary, the true route to x after its last larger in-bank
predecessor p can include genuine separators x<y<p. These are the only
possible holes inside the old lower block. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset Mixed
noncomputable section
variable {n : Nat} {T : BinaryTree Nat} {w : Fin n→Nat}

/-- Stop just before the first increasing lower path frame above M. Every
remaining key is then strictly above M. -/
private theorem old_span (B : BinaryTree Nat) (bst : B.IsBST) (x M : Nat) (mx : M < x) :
    ∃head tail : List Nat,visited B x=head++tail ∧
      (∀y∈head,y≤M ∨ x < y) ∧ (∀y∈tail,M < y) := by
  induction B with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | node k l r il ir =>
    rcases Nat.lt_trichotomy x k with low|eq|high
    · obtain ⟨a,b,ab,yes,no⟩:=il (IsBST_left_of_IsBST bst)
      refine ⟨k::a,b,by simp [visited,low.ne,low,ab],?_,no⟩
      intro y ym
      rcases List.mem_cons.1 ym with rfl|m
      · exact Or.inr low
      · exact yes y m
    · subst k
      exact ⟨[],[x],by simp [visited],by simp,by simpa using mx⟩
    · by_cases keep:k≤M
      · obtain ⟨a,b,ab,yes,no⟩:=ir (IsBST_right_of_IsBST bst)
        refine ⟨k::a,b,by simp [visited,high.ne',high.not_gt,ab],?_,no⟩
        intro y ym
        rcases List.mem_cons.1 ym with rfl|m
        · exact Or.inl keep
        · exact yes y m
      · refine ⟨[],k::visited r x,by simp [visited,high.ne',high.not_gt],by simp,?_⟩
        intro y ym
        rcases List.mem_cons.1 ym with rfl|m
        · omega
        · have ky:=gt_of_IsBST_right _ _ _ bst (visited_mem m);omega

def throughCut (T : BinaryTree Nat) (w : Fin n→Nat) (i : Fin n) (M : Nat) : Finset Nat :=
  (path T w i).toFinset.filter (fun y=>y≤M)

def gapHits (T : BinaryTree Nat) (w : Fin n→Nat) (i : Fin n) (p : Nat) : Finset Nat :=
  (path T w i).toFinset.filter (fun y=>w i < y ∧ y < p)

theorem sparse_predecessor_old (bst : T.IsBST) (has : ∀i,w i∈T) {p i : Fin n} (pi : p < i)
    (idle : ∀j:Fin n,p < j → j < i → w p < w j) (xp : w i < w p) {g M : Nat}
    (gKey : g∈T) (mKey : M∈T) (mx : M < w i) (barrier : ∀y∈path T w i,g≤y)
    (dead : ∀j:Fin n,i < j → w j < g ∨ M < w j) :
    (throughCut T w i M).card ≤ 2*(terminal T w i).card+6+2*(gapHits T w i (w p)).card := by
  obtain ⟨B,sub,which⟩:=below_at bst has pi idle
  have pre:=seq_bst bst w i.castSucc
  have own:=seq_member (has i) w i.castSucc
  obtain ⟨front,route,outside⟩:=via_subtree sub pre ((which _ own).1 xp)
  obtain ⟨ks,rest,shape,types,later⟩:=old_span B (subtree_bst pre sub) (w i) M mx
  have full : path T w i=front++ks++rest:=by simpa [path,shape,List.append_assoc] using route
  have seg : ks <:+: path T w i:=⟨front,rest,full.symm⟩
  have inc {y : Nat} (m:y∈ks) : y∈path T w i:=seg.sublist.subset m
  have source : w i∉ks:=by intro m;rcases types _ m with h|h <;> omega
  let mark := fun y:Nat=>decide (g≤y ∧ y≤M)
  have fee:=fractured_block pre own ks seg source mark (fun y h=>(of_decide_eq_true h).2.trans_lt mx)
  have unpaid:=retired_losses bst has gKey mKey dead
  have filterEq : ((loss T w i).filter mark).toFinset=
      (loss T w i).toFinset.filter (fun y=>g≤y ∧ y≤M):=by ext y;simp [mark]
  rw [←List.toFinset_card_of_nodup ((Date.losses_nodup pre own).filter mark),filterEq] at fee
  change ((loss T w i).toFinset.filter (fun y=>g≤y ∧ y≤M)).card ≤ _ at unpaid
  have cover : throughCut T w i M⊆ks.toFinset:=by
    intro y mem
    obtain ⟨hit,small⟩:=Finset.mem_filter.mp mem
    have original:=List.mem_toFinset.mp hit
    rw [full] at original
    rcases List.mem_append.mp original with early|last
    · rcases List.mem_append.mp early with pref|yes
      · have yb:=(which _ (visited_mem (List.mem_toFinset.mp hit))).1 (small.trans_lt (mx.trans xp))
        exact (outside _ pref yb).elim
      · exact List.mem_toFinset.mpr yes
    · exact ((later _ last).not_ge small).elim
  let absent:=ks.filter (fun y=>!(mark y))
  have cnt : (ks.map mark).count false=absent.length:=by
    rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
    congr 1
  have holes:absent.toFinset⊆gapHits T w i (w p):=by
    intro y ym
    have ⟨ym,neg⟩:=List.mem_filter.1 (List.mem_toFinset.1 ym)
    have gy:=barrier y (inc ym)
    have yM:¬y≤M:=by simpa [mark,gy] using neg
    have yB : y∈B:=visited_mem (shape ▸ List.mem_append_left _ ym)
    exact mem_filter.2 ⟨List.mem_toFinset.2 (inc ym),(types _ ym).resolve_left yM,
      (which _ (sub.key_mem yB)).2 yB⟩
  have nodup:=seg.sublist.nodup (visited_nodup _ pre)
  have cost:=card_le_card holes
  rw [List.toFinset_card_of_nodup (nodup.filter _)] at cost
  change absent.length ≤ (gapHits T w i (w p)).card at cost
  have pay:= (card_le_card cover).trans (List.toFinset_card_le _)
  change ks.length ≤ 2*((loss T w i).toFinset.filter _).card+2*(ks.map mark).count false+2 at fee
  omega

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.sparse_predecessor_old
