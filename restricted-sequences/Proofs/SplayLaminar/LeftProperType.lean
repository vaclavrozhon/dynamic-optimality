import SplayLaminar.ProperArm
import SplayLaminar.OwnMaximum

namespace SplayLaminar.Arm
open SplayTraversal.Fringe SplayTraversal.Physical SplayTree BinaryTree DequeSplay
open DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler Finset Classical
noncomputable section

/-- Only the local search shapes are reflected; the avoidance, names, dates
and historical charges always belong to the given original dictionary. -/
def ProperLeftVisits : Prop :=
  ∀{n lo : Nat} {T : BinaryTree Nat} (N : Nat) (w : Fin n → Nat)
    (_bst : T.IsBST) (_has : ∀i,w i∈T) (_exhaustive : ∀x∈T,∃i,w i=x)
    (_av : Avoid231 w) (_injective : Function.Injective w)
    (_bound : ∀k∈T,k≤N) (_loN : lo≤N) (hi : Fin (n+1) → Nat)
    (a b : Fin (n+1)) (_ab : a≤b)
    (_bounds : ∀i∈during a b,lo≤hi i.castSucc)
    (_future : ∀i∈during a b,w i<lo → ∀y∈rowHits T w i lo (hi i.castSucc),∃d : Fin n,i<d ∧ w d=y)
    (_rightIdle : ∀i∈during a b,hi i.castSucc<w i → rowHits T w i lo (hi i.castSucc)=[])
    (_exterior : ∀i∈during a b,(w i<lo ∨ hi i.castSucc<w i) → hi i.succ=hi i.castSucc)
    (_own : ∀i∈during a b,lo≤w i → w i≤hi i.castSucc → hi i.succ=w i-1 ∧ 0<w i ∧
       ∃m : NearMatch,m.before=clip (N-w i) (N-lo) (invT N (splaySeq T w i.castSucc)) ∧
         m.after=clip (N-w i+1) (N-lo) (invT N (splaySeq T w i.succ))),
    (∑i∈during a b,if w i<lo then (rowHits T w i lo (hi i.castSucc)).length else 0)≤
      3*(T.toKeyList.filter (inRange lo (hi a))).length+
        (∑i∈during a b,if w i<lo then 7*positive T w i lo (hi i.castSucc)+(receiptKeys T w i lo (hi i.castSucc)).card
          else if w i≤hi i.castSucc then 5 else 0)

end
end SplayLaminar.Arm
