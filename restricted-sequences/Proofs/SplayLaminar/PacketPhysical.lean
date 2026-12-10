import SplayLaminar.PacketBills
import SplayLaminar.PacketEstimate
import SplayLaminar.PacketWordColors
import SplayLaminar.PacketSiteFees

namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem scaled_far {t d q p V F:Nat} (pos:1≤t)
    (all:∀k:Nat,(k+1)*F≤(k+1)*(3*(d*k)+7*q+p)+2*V) :
    t*F≤3*t^2*d+t*(7*q+p)+2*V := by
  have inv:=all (t-1)
  rw [Nat.sub_add_cancel pos] at inv
  have sub: t-1≤t:=Nat.sub_le _ _
  have le:=Nat.mul_le_mul_left d sub
  have bound:=Nat.mul_le_mul_left t (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 3 le) (7*q)) p)
  calc
    _≤_:=inv
    _≤t*(3*(d*t)+7*q+p)+2*V:=Nat.add_le_add_right bound _
    _=_:=by ring

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

theorem reset_list_price (r:SweepRow hi l l' t u) (f:Nat→Nat):
    (r.resetsAt f).card≤r.chargedFar f := by
  cases r with
  | idle | own=>simp [resetsAt,chargedFar]
  | far m=>exact (List.toFinset_card_le _).trans_eq (Retirement.resetList_length f m none)

theorem root_volume (r:SweepRow hi l l' t u) : r.roots.card≤r.paidOwn+r.contactsAt.card := by
  cases r with
  | idle | far=>simp [roots,paidOwn,contactsAt]
  | own x T m bst has lx xh src shape tape=>
    change (ends m).card≤1+(ownTape m).unzip.1.toFinset.card
    rw [roots_tape,Nat.add_comm 1]
    exact card_insert_le _ _

theorem cross_left (r:SweepRow hi l l' t u) (f:Nat→Nat) {m:NearMatch} {y p:Nat}
    (actual:r.ownMatch=some m) (paid:(y,some p)∈captured m) (diff:f p≠f y) : r.Cross f p := by
  cases r with
  | idle | far=>simp [ownMatch] at actual
  | own x T M bst has lx xh src shape tape=>
    obtain rfl: M=m:=Option.some.inj actual
    exact ⟨p,y,(pair_edges _ _ _).2 paid,diff,.inl rfl⟩

end SweepRow

def physicalConstant :=
  (200*(Sweep.sparseConstant+1))*(200*(Sweep.sparseConstant+1)+1)^2

namespace Sweep
variable {n hi : Nat}

theorem word_cubic {lo:Fin (n+1)→Nat} {a b:Fin (n+1)} {T:BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (H:Sweep n hi) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (states:∀i,H.state i=clip (H.cut i) hi (splaySeq T w (phaseDate a b i)))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (active:∀i∈during a b,lo i.castSucc≤w i→w i≤hi→∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) (t:Nat) (pos:1≤t) :
    t*(∑i∈during a b,(colors f (rowHits T w i (lo i.castSucc) hi)).card) ≤
      physicalConstant*(t^4*((palette (H.state 0) f).card+1)+t^2*
        ((∑i∈during a b,positive T w i (lo i.castSucc) hi)+
         (∑i∈during a b,((rowHits T w i (lo i.castSucc) hi).toFinset∩Gap.receiverSet T w i).card)+1)+
        (∑i∈during a b,(rowHits T w i (lo i.castSucc) hi).length)) := by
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
  have regular (k:Nat) (kp:1≤k): k*R≤3*k^2*g+k*(7*q+p)+2*V := by
    have raw:=scaled_far kp (fun s=>H.far_bill P cuts real f mono _ cover s)
    exact raw.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.add_le_add_left payF _)) _)
      (Nat.mul_le_mul_left 2 fV))
  have prep:(t^2)*R≤3*t^4*g+(t^2)*(7*q+p)+2*V:=by
    have h:=regular (t^2) (Nat.one_le_pow _ _ pos)
    convert h using 1 <;> ring
  have select:2*(t^2)*S.card≤(2*g+1)*t^4+4*V+2*(t^2)*(R+q):=by
    have h:=H.selection_bound mono one (t^2)
    rw [Finset.sum_add_distrib] at h
    have large:=Nat.mul_le_mul_left (2*(t^2)) (Nat.add_le_add smaller exactQ)
    have v:=Nat.mul_le_mul_left 4 rV
    have full:=h.trans (Nat.add_le_add (Nat.add_le_add_left v _) large)
    convert full using 1 <;> ring
  have marks:=H.marked_size S cap capTop
  have packet:2*t*L≤(2*g+Z.card+2)*t^2+4*V:= (H.loss_census mono one Z t).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 rV) _)
  have finer:t*fine≤3*t^2*(Z.card+1)+t*(7*q+p)+2*V:=by
    have raw:=scaled_far pos (fun s=>H.fine_far_bill P cuts real Z s)
    exact raw.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left t (Nat.add_le_add_left payF _)) _)
      (Nat.mul_le_mul_left 2 fV))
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
  have bill:=proper_estimate t sparseConstant g q p V R S.card Z.card L R fine Sc Uc F losses
    (H.nearCells f) J pos prep select marks packet (regular t pos) finer chosen quiet proj arm (by omega) whole
  have qword:=H.word_positives P cuts real
  have receipt:=H.native_receipt_budget P cuts real
  change q≤_ at qword
  change p≤_ at receipt
  exact bill.trans (Nat.mul_le_mul_left physicalConstant (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left (t^2) (Nat.add_le_add_right (Nat.add_le_add qword receipt) 1)) _) _))

#print axioms word_cubic
end Sweep
end
end SplayLaminar.Packet
