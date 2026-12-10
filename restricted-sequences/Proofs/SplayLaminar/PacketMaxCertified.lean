import SplayLaminar.PacketMaxTransfer
import SplayLaminar.PacketCertified

/-! Boolean contacts in a genuine maximum-query phase, with every row,
receiving key, and active color priced on the original unreflected word. -/
namespace SplayLaminar.Packet.Mirror
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath
open SplayTraversal.Fringe SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n N : Nat}

theorem max_cubic {T : BinaryTree Nat} {w : Fin n → Nat} (bst : T.IsBST) (has : ∀i,w i∈T)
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
    (t:Nat) (pos:1≤t) :
    t*(∑i∈during a b,(colors f (rowHits T w i l (top i.castSucc))).card) ≤
      physicalConstant*(t^4*((palette (clip l (top a) (splaySeq T w a)) f).card+1)+t^2*
        ((∑i∈during a b,positive T w i l (top i.castSucc))+
         (∑i∈during a b,((rowHits T w i l (top i.castSucc)).toFinset∩Gap.receiverSet T w i).card)+1)+
        (∑i∈during a b,(rowHits T w i l (top i.castSucc)).length)) := by
  apply max_transfer bst has inj bound l top ln tn a b ab valid active quiet stable own ownActive f mono single t (t^4) (t^2) physicalConstant
  intro n hi lo a b T w P active f mono singles
  exact P.cubic active f mono singles t pos

end
end SplayLaminar.Packet.Mirror
#print axioms SplayLaminar.Packet.Mirror.max_cubic
