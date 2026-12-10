import SplayLaminar.PacketPhysical
import SplayLaminar.PacketHarmonicFar
import SplayLaminar.PacketMarkedLossLog
import SplayLaminar.PacketFirstLog
import SplayLaminar.PacketLogLedger

namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable


def logConstant :=
  let c:=2000*(Sweep.sparseConstant+1)
  c*(c+1)^2

private theorem log_pred_pow (h:Nat) : (2^h-1).log2≤h := by
  by_cases z:2^h-1=0
  · simp [z]
  · apply Nat.le_of_lt_succ
    apply (Nat.log2_lt z).2
    rw [pow_succ]
    have pos:0<(2:Nat)^h:=by positivity
    omega

namespace Sweep
variable {n hi : Nat}

theorem word_logarithmic {lo:Fin (n+1)→Nat} {a b:Fin (n+1)} {T:BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (H:Sweep n hi) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (states:∀i,H.state i=clip (H.cut i) hi (splaySeq T w (phaseDate a b i)))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active:∀i∈during a b,lo i.castSucc≤w i→w i≤hi→∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) (h:Nat) :
    2^h*(∑i∈during a b,(colors f (rowHits T w i (lo i.castSucc) hi)).card) ≤
      logConstant*(2^h*(h+1)^3*((palette (H.state 0) f).card+1)+2^h*(h+1)^2*
        ((∑i∈during a b,positive T w i (lo i.castSucc) hi)+
         (∑i∈during a b,((rowHits T w i (lo i.castSucc) hi).toFinset∩Gap.receiverSet T w i).card)+1)+
        (∑i∈during a b,(rowHits T w i (lo i.castSucc) hi).length)) := by
  let t:=2^h
  let d:=h+1
  have pos: 1≤t:=Nat.one_le_pow _ _ (by decide)
  have dpos:1≤d:=by dsimp [d];omega
  have scales:d≤t:=Nat.lt_two_pow_self
  have pow3:2^(3*h)=t^3:=by rw [Nat.mul_comm 3 h,pow_mul]
  have pow2:2^(2*h)=t^2:=by rw [Nat.mul_comm 2 h,pow_mul]
  let cap:=hi+1
  let S:=H.selected f
  let Z:=H.marked S cap
  let g:=(palette (H.state 0) f).card
  let q:=H.positives
  let p:=H.nearFees T w+H.farFees T w
  let V:=∑i∈during a b,(rowHits T w i (lo i.castSucc) hi).length
  let R:=H.farCells f
  let L:=(H.lossRows f Z).card
  let fine:=H.farCells (GapProjection.fineColor Z)
  let Sc:=H.chosenSingles S
  let Uc:=H.quietSingles f Z
  let qs:=∑i:Fin n,(H.step i).paidOwn
  let F:=∑i:Fin n,(H.step i).projectionSingles Z cap
  let losses:=∑i:Fin n,(H.step i).selectionLosses S
  let J:=∑i∈during a b,(colors f (rowHits T w i (lo i.castSucc) hi)).card
  have capTop (y) (ym:y∈(H.state 0).inorder) : y<cap:=by
    rw [states] at ym
    exact Nat.lt_succ_of_le (clip_range _ _ _ _ ym).2
  have native:=H.word_volume P cuts real
  have rV:(∑i:Fin n,(H.step i).roots.card)≤V:=
    (sum_le_sum (fun i _=>(H.step i).root_volume)).trans ((Nat.le_add_right _ _).trans native)
  have fV:H.farVolume≤V:=(Nat.le_add_left _ _).trans native
  have exactQ:qs≤q:=sum_le_sum (fun i _=>Nat.le_add_right _ _)
  have farR:=H.resets_le_colors f mono
  have smaller:(∑i:Fin n,((H.step i).resetsAt f).card)≤R:=
    (sum_le_sum (fun i _=>(H.step i).reset_list_price f)).trans farR
  have payF:H.farFees T w≤p:=Nat.le_add_left _ _
  have payN:H.nearFees T w≤p:=Nat.le_add_right _ _
  have cover (y) (ym:y∈(H.state 0).inorder) : f y∈palette (H.state 0) f:=
    List.mem_toFinset.2 (List.mem_map_of_mem ym)

  have coarse:t^3*R≤t^3*(108*d*g+124*q+24*p)+2*V:=by
    have a:=H.harmonic_far P cuts real f mono _ cover (3*h)
    rw [pow3] at a
    change t^3*R≤t^3*(36*(3*h+1)*g+124*q+24*H.farFees T w)+2*H.farVolume at a
    apply a.trans
    have coeff:36*(3*h+1)≤108*d:=by dsimp [d];omega
    gcongr
  have select:t^2*S.card≤t^2*((R+q)+2*((2*g+(R+q)+2)*(11*d)+3*q)+2*p)+2*V:=by
    have a:=H.selection_log P cuts real active f mono one (t^2-1)
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ pos)] at a
    have exc:(H.exceptions f).card≤R+q:=(H.exceptions_size f).trans (Nat.add_le_add smaller exactQ)
    have lg:=log_pred_pow (2*h)
    rw [pow2] at lg
    have coef:5+3*((t^2-1).log2+1)≤11*d:=by dsimp [d];omega
    apply a.trans
    dsimp only [S,g] at *
    gcongr
  have marks:=H.marked_size S cap capTop
  have packet:t*L≤t*((2*g+Z.card+2)*(8*d)+3*q+p)+V:=by
    have a:=H.marked_loss_log P cuts real active f mono one cap (t-1)
    dsimp only at a
    rw [Nat.sub_add_cancel pos] at a
    have lg:=log_pred_pow h
    have coef:5+3*((t-1).log2+1)≤8*d:=by dsimp [t,d];omega
    apply a.trans
    gcongr
  have finer:t*fine≤t*(36*d*(Z.card+1)+124*q+24*p)+2*V:=by
    have all (y:Nat) (_:y∈(H.state 0).inorder) : GapProjection.fineColor Z y∈Finset.range (Z.card+1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
    have a:=H.harmonic_far P cuts real (GapProjection.fineColor Z) (GapProjection.fine_monotone Z) _ all h
    rw [Finset.card_range] at a
    apply a.trans
    gcongr
  have sep:∀i x,(H.step i).source=some x→∀w∈(H.state 0).inorder,∀y∈(H.state 0).inorder,
      w<x→x<y→f w≠f y:=by
    intro i x src w wm y ym wx xy eq
    have low:=mono wx.le
    have high:=mono xy.le
    have bad:=one i x src y ym (by omega)
    omega
  have picked:∀i m,(H.step i).ownMatch=some m→∀z p,(z,some p)∈captured m→f p≠f z→p∈S:=
    fun i m op z v hit diff=>H.cross_selected ((H.step i).cross_left f op hit diff)
  have chosen:Sc≤3*q+p+4*S.card+R:=by
    have h:=H.native_selected_fees P cuts real active f S sep picked
    change Sc≤3*qs+H.nearFees T w+4*S.card+(∑i:Fin n,(H.step i).chargedFar f) at h
    change (∑i:Fin n,(H.step i).chargedFar f)≤R at farR
    omega
  have quiet:Uc≤3*q+2*(2*g+Z.card+2)+p:=by
    have h:=H.unselected_single_colors P cuts real active f mono one Z
    change Uc≤3*qs+2*(2*g+Z.card+2)+H.nearFees T w at h
    omega
  have invoices:=H.row_invoices mono cap capTop
  obtain ⟨proj,near⟩:=invoices
  change F≤2*L+Uc+Sc at proj
  change H.nearCells f≤qs+Uc+Sc+2*(losses+L) at near
  have arm:losses≤ sparseConstant*(2*Z.card+q+F+fine):=by
    have h:=H.selected_sparse f cap capTop
    change losses≤ sparseConstant*(2*Z.card+qs+F+fine) at h
    exact h.trans (Nat.mul_le_mul_left _ (by omega))
  have whole:J≤g+H.nearCells f+R:=H.word_colors P cuts states real f mono one

  have bill:=proper_log_estimate t d sparseConstant g q p V R S.card Z.card L fine Sc Uc F losses
    (H.nearCells f) J dpos scales coarse select marks packet finer chosen quiet proj arm (by omega) whole
  have qword:=H.word_positives P cuts real
  have receipt:=H.native_receipt_budget P cuts real
  change q≤_ at qword
  change p≤_ at receipt
  exact bill.trans (Nat.mul_le_mul_left logConstant (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left (t*d^2) (Nat.add_le_add_right (Nat.add_le_add qword receipt) 1)) _) _))

#print axioms word_logarithmic
end Sweep
end
end SplayLaminar.Packet
