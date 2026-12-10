import SplayTraversal.PostorderBatchRun
import SplayTraversal.PostorderDescending
import SplayTraversal.PostorderRows

/-! A single descending batch in any dictionary, including passive keys. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset Mixed
noncomputable section
variable {n h:Nat} {T:BinaryTree Nat} {w:Fin n→Nat}

def belowFloor (T:BinaryTree Nat) (w:Fin n→Nat) (L:Nat) (i:Fin n) : Finset Nat :=
  (path T w i).toFinset.filter (fun y=>y < L)

def aboveFloor (T:BinaryTree Nat) (w:Fin n→Nat) (L:Nat) (i:Fin n) : Finset Nat :=
  (lower T w i).filter (fun y=>L≤y)

def bankNames (T:BinaryTree Nat) (w:Fin n→Nat) (L R:Nat) : Finset Nat :=
  (names T w).filter (fun y=>L≤y ∧ y≤R)

theorem sparse_group_price : ∃C:Nat,∀{n h}(T:BinaryTree Nat)(w:Fin n→Nat)(r:Fin n)(d:Fin h→Fin n)(L:Nat),
    Physical.Record.BatchRows w r d→T.IsBST→(∀i,w i∈T)→StrictAnti (w ∘ d)→
    (∀j,L≤w (d j))→(∀j,w (d j)≤w r)→
    (∑j,(aboveFloor T w L (d j)).card)≤ C*((bankNames T w L (w r)).card+
      ∑j,(belowFloor T w L (d j)).card) := by
  obtain ⟨C,bill⟩:=Physical.Record.descending_price
  refine ⟨C+1,?_⟩
  intro n h T w r d L data bst has dec lowVal cap
  let v:=w ∘ d
  let U:=Physical.Record.miniature T w r
  have compared(j:Fin h):=Physical.Record.batch_compare data bst has cap j
  have fee:=bill U v (seq_bst bst _ _) (fun j=>seq_member (has _) _ _) dec
  let D:=bankNames T w L (w r)
  let extras:=(univ:Finset (Fin h)).biUnion (fun j=>belowFloor T w L (d j))
  have supp:names U v ⊆ D ∪ extras := by
    intro y ym
    obtain ⟨j,_,seen⟩:=mem_biUnion.1 ym
    have hit:=List.mem_toFinset.1 seen
    by_cases low:L≤y
    · exact mem_union_left _ (mem_filter.2 ⟨(compared j).real_name _ hit,low,(compared j).upper_cap _ hit⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨j,mem_univ _,mem_filter.2 ⟨
        List.mem_toFinset.2 ((compared j).old_hit _ ((Nat.lt_of_not_ge low).trans_le (lowVal j)) hit),
          Nat.lt_of_not_ge low⟩⟩)
  have sz:(names U v).card≤D.card+∑j,(belowFloor T w L (d j)).card :=
    ((card_le_card supp).trans (card_union_le ..)).trans (Nat.add_le_add_left card_biUnion_le _)
  cases h with
  | zero=>simp
  | succ h=>
    have row(j:Fin (h+1)):(aboveFloor T w L (d j)).card≤(if j=0 then D.card else 0)+(path U v j).length:=by
      by_cases first:j=0
      · have cover:aboveFloor T w L (d j)⊆D:=by
          intro y ym;obtain ⟨pl,lo⟩:=mem_filter.1 ym
          have ⟨seen,sm⟩:=mem_filter.1 pl
          exact mem_filter.2 ⟨mem_biUnion.2 ⟨d j,mem_univ _,seen⟩,lo,sm.le.trans (cap _)⟩
        rw [if_pos first];exact (card_le_card cover).trans (Nat.le_add_right ..)
      · have positive:0 < j.val:=Nat.pos_of_ne_zero (fun eq=>first (Fin.ext eq))
        have cover:aboveFloor T w L (d j)⊆(path U v j).toFinset:=by
          intro y ym
          have ⟨pm,sm⟩:=mem_filter.1 (mem_filter.1 ym).1
          exact List.mem_toFinset.2 ((compared j).lower_hit positive _ sm (List.mem_toFinset.1 pm))
        simpa [first] using (card_le_card cover).trans (List.toFinset_card_le _)
    have total:=sum_le_sum (s:=univ) (fun j _=>row j)
    rw [sum_add_distrib] at total
    simp only [sum_ite_eq',mem_univ,ite_true] at total
    exact total.trans ((Nat.add_le_add_left (fee.trans (Nat.mul_le_mul_left C sz)) _).trans (by
      change D.card+C*(D.card+_)≤(C+1)*(D.card+_)
      rw [Nat.succ_mul];omega))

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.sparse_group_price
