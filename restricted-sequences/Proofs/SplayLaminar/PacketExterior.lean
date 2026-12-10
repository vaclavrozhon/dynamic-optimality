import SplayLaminar.PacketSweepInvoice
import SplayTraversal.ComponentReceipts

/-! Where the old cut came from matters only on the first own row. All
later low-exterior partners lie across a genuine, previously queried wall. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open SplayTraversal.Fringe SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

def nativeMates (y q : Nat) : SweepRow hi l l' t u → Prop
  | .own _ x T .. => Mates (descend T x).2 y q
  | _ => False

theorem source_step (r : SweepRow hi l l' t u) :
    (r.source=none ∧ l'=l) ∨ ∃x,r.source=some x ∧ l≤x ∧ l'=x+1 := by
  cases r with
  | idle => exact .inl ⟨rfl,rfl⟩
  | far => exact .inl ⟨rfl,rfl⟩
  | own x T m bst has lx xh sx st tp =>
    exact .inr ⟨x,by simp [source,ownMatch,sx],lx,rfl⟩

theorem exterior_mate (r : SweepRow hi l l' t u) (S : Finset Nat) {y}
    (served : y∈r.lowExterior S) :
    y∈S ∧ ∃x,r.source=some x ∧ l≤x ∧ ∃q,q<l ∧ r.nativeMates y q := by
  cases r with
  | idle => simp [lowExterior] at served
  | far => simp [lowExterior] at served
  | own x T m bst has lx xh sx st tp =>
    obtain ⟨sel,q,ql,_,mat⟩:=mem_filter.1 served
    exact ⟨(mem_filter.1 sel).1,x,by simp [source,ownMatch,sx],lx,q,ql,mat⟩
end SweepRow

namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

theorem floor_origin (i : Fin (n+1)) :
    (∀j : Fin n,j.val< i.val→(H.step j).source=none) ∨
    ∃j : Fin n,∃x,j.val< i.val ∧ (H.step j).source=some x ∧ H.cut i=x+1 := by
  induction i using Fin.induction with
  | zero => exact .inl (fun j h=>by change j.val<0 at h;omega)
  | succ i ih =>
    obtain h|⟨x,is,_,up⟩:=(H.step i).source_step
    · rcases ih with none|⟨j,x,ji,is,old⟩
      · left
        intro j ji
        by_cases equality:j=i
        · exact equality ▸ h.1
        · exact none j (by change j.val< i.val; have:=Fin.val_ne_of_ne equality; change j.val< i.val+1 at ji; omega)
      · exact .inr ⟨j,x,by change j.val< i.val at ji;change j.val< i.val+1;omega,is,h.2.trans old⟩
    · exact .inr ⟨i,x,by change i.val< i.val+1;omega,is,up⟩

/-- One exceptional first own row, then only the literal native
component-crossing receiver on each date. Applicable to a proper phase
on its original dates with idle padding. -/
theorem low_exterior_sites {γ : Type*} [DecidableEq γ] (label : Nat→γ) (S : Finset Nat) (T : BinaryTree Nat) (w : Fin n→Nat)
    (clock : ∀i x,(H.step i).source=some x → w i=x)
    (native : ∀i y q,(H.step i).nativeMates y q → Mates (descend (splaySeq T w i.castSucc) (w i)).2 y q)
    (inside : ∀i y,y∈(H.step i).lowExterior S→InComponent w i y) :
    (∑i,(((H.step i).lowExterior S).image label).card)≤(S.image label).card+∑i,((H.step i).lowExterior S∩Gap.receiverSet T w i).card := by
  let first:=fun i : Fin n=>(H.step i).source≠none ∧ ∀j : Fin n,j < i →(H.step j).source=none
  let F:=Finset.univ.filter first
  have unique:F.card≤1:=Finset.card_le_one.2 (by
    intro i im j jm
    obtain ⟨ion,ip⟩:= (mem_filter.1 im).2
    obtain ⟨jon,jp⟩:= (mem_filter.1 jm).2
    rcases lt_trichotomy i j with ij|e|ji
    · exact False.elim (ion (jp i ij))
    · exact e
    · exact False.elim (jon (ip j ji)))
  have row (i : Fin n) : (((H.step i).lowExterior S).image label).card ≤
      (if i∈F then (S.image label).card else 0)+((H.step i).lowExterior S∩Gap.receiverSet T w i).card := by
    by_cases atFirst:i∈F
    · have sub:(H.step i).lowExterior S⊆S:=fun _ m=>((H.step i).exterior_mate S m).1
      simpa [atFirst] using (card_le_card (image_mono label sub : ((H.step i).lowExterior S).image label⊆S.image label)).trans (Nat.le_add_right _ ((H.step i).lowExterior S∩Gap.receiverSet T w i).card)
    · simp only [atFirst,ite_false,zero_add]
      apply card_image_le.trans
      apply card_le_card
      intro y ym
      obtain ⟨inS,x,sx,lx,q,ql,mat⟩:=(H.step i).exterior_mate S ym
      apply mem_inter.2 ∘ And.intro ym
      rcases H.floor_origin i.castSucc with none|⟨j,a,ji,src,wall⟩
      · exact False.elim (atFirst (mem_filter.2 ⟨mem_univ _,fun e=>by rw [sx] at e;contradiction,none⟩))
      · have wx:=clock i x sx
        have wj:=clock j a src
        apply Gap.receipt_for (native i y q mat) (inside i y ym)
        intro online
        have prior:=online.1 j ji (show w j<w i by omega)
        omega
  have sumRows:=Finset.sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [Finset.sum_add_distrib] at sumRows
  have constant:(∑i : Fin n,if i∈F then (S.image label).card else 0)=F.card*(S.image label).card:=by
    rw [←Finset.sum_filter];simp [F]
  rw [constant] at sumRows
  exact sumRows.trans (Nat.add_le_add_right (by simpa using Nat.mul_le_mul_right (S.image label).card unique) _)

theorem low_exterior_labels {γ : Type*} [DecidableEq γ] (label : Nat→γ) (S : Finset Nat) (T : BinaryTree Nat) (w : Fin n→Nat)
    (clock : ∀i x,(H.step i).source=some x → w i=x)
    (native : ∀i y q,(H.step i).nativeMates y q → Mates (descend (splaySeq T w i.castSucc) (w i)).2 y q)
    (inside : ∀i y,y∈(H.step i).lowExterior S→InComponent w i y) :
    (∑i,(((H.step i).lowExterior S).image label).card)≤(S.image label).card+∑i,(S∩Gap.receiverSet T w i).card := by
  apply (H.low_exterior_sites label S T w clock native inside).trans
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro y ym
  obtain ⟨served,recv⟩:=Finset.mem_inter.1 ym
  exact Finset.mem_inter.2 ⟨((H.step i).exterior_mate S served).1,recv⟩

theorem low_exterior_receipts (S : Finset Nat) (T : BinaryTree Nat) (w : Fin n→Nat)
    (clock : ∀i x,(H.step i).source=some x → w i=x)
    (native : ∀i y q,(H.step i).nativeMates y q → Mates (descend (splaySeq T w i.castSucc) (w i)).2 y q)
    (inside : ∀i y,y∈(H.step i).lowExterior S→InComponent w i y) :
    (∑i,((H.step i).lowExterior S).card)≤S.card+∑i,(S∩Gap.receiverSet T w i).card := by
  simpa using H.low_exterior_labels id S T w clock native inside

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.low_exterior_receipts
