import SplayLaminar.PacketMaxTransfer
import SplayLaminar.PacketLogCertified

/-! Boolean contacts in a genuine maximum-query phase, with every row,
receiving key, and active color priced on the original unreflected word. -/
namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath
open SplayTraversal.Fringe SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n N : Nat}

theorem max_logarithmic {T : BinaryTree Nat} {w : Fin n → Nat} (bst : T.IsBST) (has : ∀i,w i∈T)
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
    (h:Nat) :
    2^h*(∑i∈during a b,(colors f (rowHits T w i l (top i.castSucc))).card) ≤
      logConstant*(2^h*(h+1)^3*((palette (clip l (top a) (splaySeq T w a)) f).card+1)+2^h*(h+1)^2*
        ((∑i∈during a b,positive T w i l (top i.castSucc))+
         (∑i∈during a b,((rowHits T w i l (top i.castSucc)).toFinset∩Gap.receiverSet T w i).card)+1)+
        (∑i∈during a b,(rowHits T w i l (top i.castSucc)).length)) := by
  apply max_transfer bst has inj bound l top ln tn a b ab valid active quiet stable own ownActive f mono single (2^h) (2^h*(h+1)^3) (2^h*(h+1)^2) logConstant
  intro n hi lo a b T w P active f mono singles
  exact P.logarithmic active f mono singles h

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.max_logarithmic
