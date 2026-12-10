import SplayLaminar.PacketWindowMirror
import SplayLaminar.PacketMirrorColors

/-! Boolean contacts in a genuine maximum-query phase, with every row,
receiving key, and active color priced on the original unreflected word. -/
namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath
open SplayTraversal.Fringe SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n N : Nat}

private theorem clip_back {T : BinaryTree Nat} {lo high p:Nat} (bst:T.IsBST)
    (bound:∀y∈T,y≤N) (hn:high≤N) (ln:lo≤N)
    (mem:p∈(clip (N-high) (N-lo) (invT N T)).inorder) :
    p≤N ∧ N-p∈(clip lo high T).inorder := by
  rw [clip_filter _ (inv_bst bst bound)] at mem
  obtain ⟨q,h⟩:=List.mem_filter.1 mem
  have span:=of_decide_eq_true h
  rw [inv_keys] at q
  obtain ⟨v,old,eq⟩:=List.mem_map.1 q
  have vt:=List.mem_reverse.1 old
  have vn:=bound _ (mem_iff_mem_toKeyList.2 vt)
  have pv:p≤N:=by omega
  have back:N-p=v:=by omega
  rw [back,clip_filter _ bst]
  exact ⟨pv,List.mem_filter.2 ⟨vt,decide_eq_true (by
    change N-high≤p ∧ p≤N-lo at span
    omega)⟩⟩

private theorem palette_back {T : BinaryTree Nat} {lo hi N:Nat} (bst:T.IsBST)
    (bound:∀y∈T,y≤N) (hn:hi≤N) (ln:lo≤N) (f:Nat→Nat) :
    (palette (clip (N-hi) (N-lo) (invT N T)) (color N f)).card ≤
    (palette (clip lo hi T) f).card := by
  let C:=palette (clip lo hi T) f
  have sub : palette (clip (N-hi) (N-lo) (invT N T)) (color N f) ⊆ C.image (f N-·) := by
    intro q qm
    obtain ⟨p,mem,eq⟩ := List.mem_map.1 (List.mem_toFinset.1 qm)
    have pm:= (clip_back bst bound hn ln mem).2
    exact mem_image.2 ⟨f (N-p),List.mem_toFinset.2 (List.mem_map_of_mem pm),eq⟩
  exact (card_le_card sub).trans card_image_le

def MinPrice (den startup fee factor:Nat) : Prop :=
  ∀{n hi:Nat} {lo:Fin (n+1)→Nat} {a b:Fin (n+1)} {T:BinaryTree Nat} {w:Fin n→Nat}
    (_P:Proper T w lo hi a b)
    (_active:∀i∈during a b,lo i.castSucc≤w i→w i≤hi→∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (_mono:Monotone f)
    (_single:∀i∈during a b,lo i.castSucc≤w i→w i≤hi→
      ∀p∈(clip (lo a) hi (splaySeq T w a)).inorder,f p=f (w i)→p=w i),
    den*(∑i∈during a b,(colors f (rowHits T w i (lo i.castSucc) hi)).card) ≤
      factor*(startup*((palette (clip (lo a) hi (splaySeq T w a)) f).card+1)+fee*
        ((∑i∈during a b,positive T w i (lo i.castSucc) hi)+
         (∑i∈during a b,((rowHits T w i (lo i.castSucc) hi).toFinset∩Gap.receiverSet T w i).card)+1)+
        (∑i∈during a b,(rowHits T w i (lo i.castSucc) hi).length))

theorem max_transfer {T : BinaryTree Nat} {w : Fin n → Nat} (bst : T.IsBST) (has : ∀i,w i∈T)
    (inj : Function.Injective w) (bound : ∀y∈T,y≤N) (l : Nat) (top : Fin (n+1) → Nat)
    (ln : l≤N) (tn : ∀i,top i≤N) (a b : Fin (n+1)) (ab:a≤b)
    (valid : ∀i∈during a b,l≤top i.castSucc)
    (active : ∀i∈during a b,w i<l → ∀y∈rowHits T w i l (top i.castSucc),InComponent w i y)
    (quiet : ∀i∈during a b,top i.castSucc<w i → rowHits T w i l (top i.castSucc)=[])
    (stable : ∀i∈during a b,(w i<l∨top i.castSucc<w i) → top i.succ=top i.castSucc)
    (own : ∀i∈during a b,l≤w i → w i≤top i.castSucc → top i.succ=w i-1∧0<w i)
    (ownActive:∀i∈during a b,l≤w i → w i≤top i.castSucc →
      ∀y∈rowHits T w i l (top i.castSucc),InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f)
    (single:∀i∈during a b,l≤w i → w i≤top i.castSucc →
      ∀p∈(clip l (top a) (splaySeq T w a)).inorder,f p=f (w i)→p=w i)
    (den startup fee factor:Nat) (oracle:MinPrice den startup fee factor) :
    den*(∑i∈during a b,(colors f (rowHits T w i l (top i.castSucc))).card) ≤
      factor*(startup*((palette (clip l (top a) (splaySeq T w a)) f).card+1)+fee*
        ((∑i∈during a b,positive T w i l (top i.castSucc))+
         (∑i∈during a b,((rowHits T w i l (top i.castSucc)).toFinset∩Gap.receiverSet T w i).card)+1)+
        (∑i∈during a b,(rowHits T w i l (top i.castSucc)).length)) := by
  let T':=invT N T
  let v:=fun i=>N-w i
  let floor:=fun i=>N-top i
  have wn (i:Fin n):w i≤N:=bound _ (has i)
  have P:=max_packet bst has inj bound l top ln tn a b ab valid active quiet stable own
  have initial:=reflected_word bound has a
  have startBST:=seq_bst bst w a
  have startBound:=state_bound bound w a
  have eligible : ∀i∈during a b,floor i.castSucc≤v i → v i≤N-l →
      ∀y∈rowHits T' v i (floor i.castSucc) (N-l),InComponent v i y := by
    intro i im low high y seen
    have wc:=wn i;have tc:=tn i.castSucc
    change N-top i.castSucc≤N-w i at low
    change N-w i≤N-l at high
    have listEq:=row_names bound has i ln (tn i.castSucc)
    have actual:N-y∈rowHits T w i l (top i.castSucc):=listEq ▸ List.mem_map_of_mem seen
    have original:=ownActive i im (by omega) (by omega) _ actual
    have yN:y≤N:=by
      have yT:=visited_mem ((List.mem_filter.1 seen).1)
      change y∈splaySeq (invT N T) (fun i=>N-w i) i.castSucc at yT
      rw [reflected_word bound has,mem_iff_mem_toKeyList,inv_keys] at yT
      obtain ⟨p,_,rfl⟩:=List.mem_map.1 yT
      exact Nat.sub_le ..
    exact (by simpa [v,Nat.sub_sub_self yN] using (component wn i (Nat.sub_le N y)).2 original)
  have singles : ∀i∈during a b,floor i.castSucc≤v i → v i≤N-l →
      ∀p∈(clip (floor a) (N-l) (splaySeq T' v a)).inorder,color N f p=color N f (v i)→p=v i := by
    intro i im low high p pm colors_
    change p∈(clip (N-top a) (N-l) (splaySeq (invT N T) (fun i=>N-w i) a)).inorder at pm
    rw [initial] at pm
    obtain ⟨pn,original⟩:=clip_back startBST startBound (tn a) ln pm
    have wc:=wn i;have tc:=tn i.castSucc
    change N-top i.castSucc≤N-w i at low
    change N-w i≤N-l at high
    have fw:=mono wc;have fp:=mono (Nat.sub_le N p)
    change f N-f (N-p)=f N-f (N-(N-w i)) at colors_
    rw [Nat.sub_sub_self wc] at colors_
    have back:=single i im (by omega) (by omega) _ original (by omega)
    change p=N-w i
    omega
  have bill:=oracle P eligible (color N f) (color_mono N f mono) singles
  have price (i:Fin n) := row_colors has bound i ln (tn i.castSucc) f mono
  have fees (i:Fin n) := row_receipts bst has bound i ln (tn i.castSucc)
  have volumes (i:Fin n) : (rowHits T' v i (floor i.castSucc) (N-l)).length=
      (rowHits T w i l (top i.castSucc)).length := by
    simpa [T',v,floor] using congrArg List.length (row_names bound has i ln (tn i.castSucc))
  have positive_ (i:Fin n) : positive T' v i (floor i.castSucc) (N-l)=positive T w i l (top i.castSucc) := by
    simp only [positive,←List.length_eq_zero_iff,volumes]
  change den*(∑i∈during a b,(colors (color N f) (rowHits T' v i (floor i.castSucc) (N-l))).card) ≤
    factor*(startup*((palette (clip (floor a) (N-l) (splaySeq T' v a)) (color N f)).card+1)+fee*
      ((∑i∈during a b,positive T' v i (floor i.castSucc) (N-l))+
       (∑i∈during a b,((rowHits T' v i (floor i.castSucc) (N-l)).toFinset∩Gap.receiverSet T' v i).card)+1)+
       (∑i∈during a b,(rowHits T' v i (floor i.castSucc) (N-l)).length)) at bill
  simp only [positive_,volumes] at bill
  dsimp only [T',v,floor] at bill
  simp only [price,fees,initial] at bill
  have start:=palette_back startBST startBound (tn a) ln f
  exact bill.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right start 1)) _) _))

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.max_transfer
