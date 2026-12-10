import SplayLaminar.MixedCenterArms
import SplayLaminar.LossBlockColors

/-! A single physical window prices every fresh color on the actual rows
entering the old gap around one center. The other rows cost zero in both arms. -/
namespace SplayLaminar.Mixed.Center
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Fringe SplayTraversal.Physical
open SplayLaminar.Packet DequeSplay.StaticPath Finset SplayLaminar.Preorder
noncomputable section
attribute [local instance] Classical.propDecidable

variable {n : Nat} {T : BinaryTree Nat} {w : Fin n → Nat}

def pay (h g rows rcv vol : Nat) := logConstant*
  (2^h*(h+1)^3*(g+1)+2^h*(h+1)^2*(rows+rcv+1)+vol)

private theorem supported_sum (W R : Finset (Fin n)) (f b : Fin n → Nat)
    (on : ∀i∈W∩R, f i≤ b i) (off : ∀i∈W,i∉R→f i=0) :
    ∑i∈W,f i ≤ ∑i∈R,b i := by
  calc
    ∑i∈W,f i=∑i∈W∩R,f i:=by
      symm
      exact sum_subset inter_subset_left (fun i iw ir=>off i iw (fun h=>ir (mem_inter.2 ⟨iw,h⟩)))
    _ ≤ ∑i∈W∩R,b i := sum_le_sum on
    _ ≤ _ := sum_le_sum_of_subset inter_subset_right

private theorem arm_totals (W R : Finset (Fin n)) (l r:Fin n→Nat)
    (quiet : ∀i∈W,i∉R→ rowHits T w i (l i) (r i)=[]) :
    (∑i∈W,positive T w i (l i) (r i)) ≤ R.card ∧
    (∑i∈W,((rowHits T w i (l i) (r i)).toFinset∩Gap.receiverSet T w i).card) ≤
      ∑i∈R,(Gap.receiverSet T w i).card ∧
    (∑i∈W,(rowHits T w i (l i) (r i)).length) ≤
      ∑i∈R,(visited (splaySeq T w i.castSucc) (w i)).length := by
  refine ⟨?_,?_,?_⟩
  · simpa using
      (supported_sum W R (fun i=>positive T w i (l i) (r i)) (fun _=>1)
         (fun _ _=>by unfold positive; split <;> omega)
         (fun i iw ir=>by simp [positive,quiet i iw ir]))
  · exact supported_sum W R _ _ (fun _ _=>card_le_card inter_subset_right)
      (fun i iw ir=>by simp [quiet i iw ir])
  · exact supported_sum W R _ _ (fun _ _=>List.length_filter_le ..)
      (fun i iw ir=>by simp [quiet i iw ir])

private theorem palette_budget (f : Nat→Nat) (g:Nat) (range' : ∀x, f x<g) (t:DequeSplay.Tree) :
    (palette t f).card≤g := by
  apply (card_le_card (t:=range g) ?_).trans_eq (card_range _)
  rintro z mz
  obtain ⟨x,_,rfl⟩:=List.mem_map.1 (List.mem_toFinset.1 mz)
  exact mem_range.2 (range' _)

theorem two_arms {M:Nat} (H:FreshHits T w) (bst:T.IsBST) (has:∀i,w i∈T)
    (cap:∀y∈T,y≤M) (inj:Function.Injective w) (t:Fin n) (a:Fin (n+1)) (at_:a≤t.castSucc)
    (R : Finset (Fin n)) (support : ∀i∈during a t.castSucc,InComponent w i (w t)→i∈R)
    (f:Nat→Nat) (mono:Monotone f) (g:Nat) (fBound:∀y,f y<g)
    (isolated:∀i∈R,∀y,f y=f (w i)→y=w i) (h:Nat) :
    2^h*((∑i∈during a t.castSucc,(colors f (rowHits T w i (lo w (w t) i.castSucc) (w t))).card)+
         (∑i∈during a t.castSucc,(colors f (rowHits T w i (w t) (hi w M (w t) i.castSucc))).card)) ≤
       2*pay h g R.card (∑i∈R,(Gap.receiverSet T w i).card)
          (∑i∈R,(visited (splaySeq T w i.castSucc) (w i)).length) := by
  let W:=during a t.castSucc
  have wb:=bounds_word has cap
  have lc:=lo_center w (w t)
  have ch:=hi_center w wb (wb t)
  have small (i:Fin n) (im:i∈W) (on:lo w (w t) i.castSucc≤w i ∧ w i≤hi w M (w t) i.castSucc) :
      i∈R := support i im ((inside_iff w wb (wb t) inj (pending_of inj (during_mem.mp im).2)).mp on)
  have out (i:Fin n) (im:i∈W) (ir:i∉R) {y:Nat}
      (hit:y∈rowHits T w i (lo w (w t) i.castSucc) (hi w M (w t) i.castSucc)) : False :=
    ir (support i im (full_active H has cap inj (during_mem.mp im).2 hit).2)
  have L:=(proper H bst has cap inj t a at_).logarithmic
    (fun i im _ _ y m=>lo_active H has cap inj (during_mem.mp im).2 m) f mono
    (fun i im l u y _ eq=>isolated i (small i im ⟨l,u.trans (ch _)⟩) y eq) h
  have U:=Mirror.max_logarithmic bst has inj cap (w t) (hi w M (w t)) (wb t)
    (fun _=>Nat.sub_le ..) a t.castSucc at_ (fun i _=>ch _)
    (fun i im _ y m=>hi_active H has cap inj (during_mem.mp im).2 m)
    (fun i im up=>hi_quiet H has cap inj (during_mem.mp im).2 up)
    (fun i _ off=>hi_stable has cap t i off) (fun i im l u=>hi_own has cap inj (during_mem.mp im).2 l u)
    (fun i im _ _ y m=>hi_active H has cap inj (during_mem.mp im).2 m)
    f mono (fun i im l u y _ eq=>isolated i (small i im ⟨(lc _).trans l,u⟩) y eq) h
  have bl:=arm_totals (T:=T) (w:=w) W R (fun i=>lo w (w t) i.castSucc) (fun _=>w t)
    (fun i im ir=>List.eq_nil_iff_forall_not_mem.mpr (fun y ym=>out _ im ir (clip_left (ch _) ym)))
  have bu:=arm_totals (T:=T) (w:=w) W R (fun _=>w t) (fun i=>hi w M (w t) i.castSucc)
    (fun i im ir=>List.eq_nil_iff_forall_not_mem.mpr (fun y ym=>out _ im ir (clip_right (lc _) ym)))
  have invoice {pal p r v:Nat}
      (pg:pal≤g) (pr:p≤R.card) (rr:r≤∑i∈R,(Gap.receiverSet T w i).card)
      (vv:v≤∑i∈R,(visited (splaySeq T w i.castSucc) (w i)).length) :
      logConstant*(2^h*(h+1)^3*(pal+1)+2^h*(h+1)^2*(p+r+1)+v) ≤
      pay h g R.card (∑i∈R,(Gap.receiverSet T w i).card)
          (∑i∈R,(visited (splaySeq T w i.castSucc) (w i)).length) := by
    unfold pay; gcongr
  have L':=L.trans (invoice (palette_budget _ _ fBound _) bl.1 bl.2.1 bl.2.2)
  have U':=U.trans (invoice (palette_budget _ _ fBound _) bu.1 bu.2.1 bu.2.2)
  rw [Nat.mul_add,two_mul]
  exact Nat.add_le_add L' U'

end
end SplayLaminar.Mixed.Center
#print axioms SplayLaminar.Mixed.Center.two_arms
