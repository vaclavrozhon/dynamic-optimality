import SplayTraversal.PostorderBatchRun
import SplayTraversal.PostorderDescending
import SplayTraversal.PostorderInvoice
import SplayTraversal.PostorderOldRows
import SplayTraversal.PostorderRows

/-! Real newer-bank lower visits are paid by independent descending histories.
The only auxiliary names outside a batch are themselves real old lower hits. -/
namespace SplayTraversal.Physical.Postorder
open SplayTree BinaryTree SplayOrdinary Finset Mixed
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n:Nat} {T:BinaryTree Nat} {w:Fin n→Nat}

def insideLower (T:BinaryTree Nat) (w:Fin n→Nat) (S:Schedule w) (i:Fin n) :=
  (lower T w i).filter (fun y=>low w (S.batch i)≤y)

private theorem dataset (S:Schedule w) {r:Fin n} (rc:Record w r) :
    Physical.Record.BatchRows w r (S.stepDate r) := by
  refine ⟨fun j h=>S.step_zero h,?_⟩
  intro j k step
  obtain ⟨order,higher⟩:=S.step_down rc step
  refine ⟨order,?_,?_⟩
  · simp only [S.step_value];have:=k.isLt;omega
  · intro t pj ji;rw [S.step_value];exact (Nat.sub_le ..).trans (higher t pj ji).le

private theorem group_price (S:Schedule w) (bst:T.IsBST) (has:∀i,w i∈T) {C:Nat}
    (bill:∀{m}(U:BinaryTree Nat)(v:Fin m→Nat),U.IsBST→(∀i,v i∈U)→StrictAnti v→
      (∑i,(path U v i).length)≤C*(names U v).card)
    (r:Fin n) (rc:Record w r) :
    (∑j,(insideLower T w S (S.stepDate r j)).card) ≤ (C+1)*(w r+1-low w r)+
       C*(∑j,(oldLower T w S (S.stepDate r j)).card) := by
  let L:=low w r
  let R:=w r
  let h:=w r+1-low w r
  let d:=S.stepDate r
  let v:=w ∘ d
  let U:=Physical.Record.miniature T w r
  have data:=dataset S rc
  have cap(j:Fin h):w (d j)≤w r:=by change w (S.stepDate r j)≤_;rw [S.step_value];omega
  have incard (j:Fin h) := Physical.Record.batch_compare data bst has cap j
  have lower (j:Fin h):L≤w (d j):=by
    have bound:=(S.batch_bounds (d j)).1
    change low w (S.batch (S.stepDate r j))≤_ at bound
    rwa [S.step_batch rc] at bound
  have dec:StrictAnti v:=by
    intro i j ij;change w (S.stepDate r j)<w (S.stepDate r i)
    rw [S.step_value,S.step_value];have := j.isLt
    change i.val < j.val at ij;change j.val < w r+1-low w r at this;omega
  have rate:=bill U v (seq_bst bst _ _) (fun j=>seq_member (has _) _ _) dec
  let extras:=(univ:Finset (Fin h)).biUnion (fun j=>oldLower T w S (d j))
  have supp:names U v ⊆ Ico L (R+1) ∪ extras := by
    intro y ym
    obtain ⟨j,_,see⟩:=mem_biUnion.1 ym
    have hit:=List.mem_toFinset.1 see
    have capY: y≤R:=(incard j).upper_cap _ hit
    by_cases inBand:L≤y
    · exact mem_union_left _ (mem_Ico.2 ⟨inBand,Nat.lt_succ_of_le capY⟩)
    · apply mem_union_right
      apply mem_biUnion.2
      refine ⟨j,mem_univ _,mem_filter.2 ⟨List.mem_toFinset.2 ((incard j).old_hit _ ((Nat.lt_of_not_ge inBand).trans_le (lower j)) hit),?_⟩⟩
      change y < low w (S.batch (S.stepDate r j));rw [S.step_batch rc];exact Nat.lt_of_not_ge inBand
  have n0:0 < h:=by have:=record_iff.1 rc;dsimp [h];omega
  let z:Fin h:=⟨0,n0⟩
  have row(j:Fin h):(insideLower T w S (d j)).card≤(if j=z then h else 0)+(path U v j).length:=by
    by_cases first:j=z
    · have domain:insideLower T w S (d j) ⊆ Ico L (R+1):=by
        intro y ym
        obtain ⟨pl,lo⟩:=mem_filter.1 ym
        have sm: y < w (d j):=(mem_filter.1 pl).2
        change low w (S.batch (S.stepDate r j))≤y at lo;rw [S.step_batch rc] at lo
        exact mem_Ico.2 ⟨lo,(sm.trans_le (cap _)).trans (Nat.lt_succ_self _)⟩
      have price:=card_le_card domain
      rw [Nat.card_Ico] at price
      rw [if_pos first];exact price.trans (Nat.le_add_right ..)
    · have positive:0 < j.val:=Nat.pos_of_ne_zero (fun eq=>first (Fin.ext eq))
      have subset:insideLower T w S (d j) ⊆ (path U v j).toFinset := by
        intro y ym
        have ⟨pathmem,small⟩:=mem_filter.1 (mem_filter.1 ym).1
        exact List.mem_toFinset.2 ((incard j).lower_hit positive _ small (List.mem_toFinset.1 pathmem))
      simpa [first] using (card_le_card subset).trans (List.toFinset_card_le _)
  have total:=sum_le_sum (s:=univ) (fun j _=>row j)
  rw [sum_add_distrib] at total
  simp only [sum_ite_eq',mem_univ,ite_true] at total
  have sc: (names U v).card ≤ h + ∑j,(oldLower T w S (d j)).card := by
    have union:=(card_le_card supp).trans (card_union_le ..)
    rw [Nat.card_Ico] at union
    exact union.trans (Nat.add_le_add_left (card_biUnion_le) _)
  change (∑j,(insideLower T w S (d j)).card) ≤ (C+1)*h+C*_
  calc
    _ ≤ h+(∑j,(path U v j).length) := total
    _ ≤ h+C*(h+∑j,(oldLower T w S (d j)).card) :=
      Nat.add_le_add_left (rate.trans (Nat.mul_le_mul_left C sc)) _
    _ = _ := by ring

theorem inside_lower_sum : ∃C:Nat,∀{n}(T:BinaryTree Nat)(w:Fin n→Nat)(S:Schedule w),
    T.IsBST→(∀i,w i∈T)→ (∑i,(insideLower T w S i).card)≤C*(n+∑i,(oldLower T w S i).card) := by
  obtain ⟨C,bill⟩:=Physical.Record.descending_price
  refine ⟨C+1,fun {n} T w S bst has=>?_⟩
  have budget:=sum_le_sum (s:=records w) (fun r rm=>group_price S bst has bill r (mem_filter.1 rm).2)
  rw [S.batch_invoice (fun i=>(insideLower T w S i).card),sum_add_distrib,←mul_sum,←mul_sum,
    S.batch_total,S.batch_invoice (fun i=>(oldLower T w S i).card)] at budget
  rw [Nat.mul_add]
  exact budget.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ C)) _)

end
end SplayTraversal.Physical.Postorder
#print axioms SplayTraversal.Physical.Postorder.inside_lower_sum
