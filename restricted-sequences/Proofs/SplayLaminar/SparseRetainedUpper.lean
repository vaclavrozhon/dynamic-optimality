import SplayLaminar.SparseRetainedLog
import SplayLaminar.SparseRetainedMass

/-! A true retained upper piece uses the same physical history as its
local dictionary, including every untouched separator subtree. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Fringe Finset Classical
open SplayLaminar.Preorder.Retained SplayLaminar.Packet
noncomputable section
variable (E:PartialExecution)

def scale (e:Nat) :=
  let C:=3*logConstant+17
  let d:=Nat.clog 2 (C*e)+1
  1+C*e*(4*d^3+2*d^2)

theorem upper_price {T U:Tree} (whole:WholeSubtree T E.input) (top:Top U T) (A:Finset Nat) (e:Nat) :
    e*sites E U A≤ scale e*((keys U).card+A.card+sites E U (forksOf U)+partners E U+1)+units E U := by
  let D:=keys U∪A
  have iso:keys U⊆D:=subset_union_left
  obtain ⟨G,gt,marks,agree⟩:=top.lifted whole E.inputBST
  obtain ⟨a,b,_,win⟩:=E.skeleton.subtree_window whole
  have eq:=date_mask E top agree win
  have fork:E.skeleton.forkNames (keys G)=forksOf U:=(native_forks E.skeleton gt).trans marks
  let W:=during a b
  have cv (D':Finset Nat) : E.maskContacts (keys G) D' W=sites E U D':=by
    unfold PartialExecution.maskContacts sites
    rw [←eq,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi:i.val∈E.skeleton.rowsOf (keys G) <;> simp [maskKept,hi]
  have pv:E.maskPartners (keys G) W=partners E U:=by
    unfold PartialExecution.maskPartners partners
    rw [←eq,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi:i.val∈E.skeleton.rowsOf (keys G) <;> simp [maskKept,hi]
  have vv:E.maskVolume (keys G) W=units E U:=by
    unfold PartialExecution.maskVolume units
    rw [←eq,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi:i.val∈E.skeleton.rowsOf (keys G) <;> simp [maskKept,hi]
  have price:=E.mask_log_absorb (native_closed E.skeleton gt)
      (D:=D) (fork ▸ (forks_names U).trans iso) a b (fun i here kept=>
        iso (keys_mem.2 ((agree _ ((win i).1 here)).1 (keys_mem.1 (mem_filter.1 kept).2)))) e
  let C:=3*logConstant+17
  let d:=Nat.clog 2 (C*e)+1
  change e*E.maskContacts (keys G) D W≤C*e*(d^3*(4*D.card+2)+d^2*(
    E.maskContacts (keys G) (E.skeleton.forkNames (keys G)) W+E.maskPartners (keys G) W+2*D.card+1))+E.maskVolume (keys G) W at price
  rw [cv,fork,cv,pv,vv] at price
  have names:D.card≤(keys U).card+A.card:=card_union_le ..
  let B:=(keys U).card+A.card+sites E U (forksOf U)+partners E U+1
  have startup:4*D.card+2≤4*B:=by dsimp only [B];omega
  have partners':sites E U (forksOf U)+partners E U+2*D.card+1≤2*B:=by dsimp only [B];omega
  have relax:=Nat.add_le_add (Nat.mul_le_mul_left (d^3) startup) (Nat.mul_le_mul_left (d^2) partners')
  have mono:sites E U A≤ sites E U D:=sum_le_sum (fun i (_:i∈dateSet E U)=>palette_mono (show A⊆D from subset_union_right))
  apply (Nat.mul_le_mul_left _ mono).trans (price.trans (Nat.add_le_add_right ?_ _))
  change C*e*_≤(1+C*e*(4*d^3+2*d^2))*B
  apply (Nat.mul_le_mul_left (C*e) relax).trans
  nlinarith only [Nat.zero_le B]

theorem empty_price (U:Tree) : sites E U ∅ ≤ (keys U).card := by
  have m (i:Fin E.dates) : ((E.names i).image (color ∅)).card≤1:=by
    have subset:(E.names i).image (color ∅)⊆{0}:=by
      intro x xm
      obtain ⟨_,_,rfl⟩:=mem_image.1 xm
      simp [color, prior]
    exact (card_le_card subset).trans_eq (card_singleton _)
  exact (sum_le_sum (fun i (_:i∈dateSet E U)=>m i)).trans (by simpa using dateSet_card E U)

#print axioms upper_price
end
end SplayLaminar.Preorder.PartialExecution.Retained
