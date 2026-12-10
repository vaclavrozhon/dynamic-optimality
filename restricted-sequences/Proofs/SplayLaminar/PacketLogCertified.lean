import SplayLaminar.PacketLogPhysical

/-! Cost of monotone rank groups in a genuine proper arm of ordinary Splay.
All inputs refer to the original word and its ordinary tree states. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {n hi : Nat}

theorem Proper.logarithmic {lo:Fin (n+1)→Nat} {a b:Fin (n+1)} {T:BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b)
    (active:∀i∈during a b,lo i.castSucc≤w i→w i≤hi→∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f)
    (single:∀i∈during a b,lo i.castSucc≤w i→w i≤hi→
      ∀p∈(clip (lo a) hi (splaySeq T w a)).inorder,f p=f (w i)→p=w i)
    (h:Nat) :
    2^h*(∑i∈during a b,(colors f (rowHits T w i (lo i.castSucc) hi)).card) ≤
      logConstant*(2^h*(h+1)^3*((palette (clip (lo a) hi (splaySeq T w a)) f).card+1)+2^h*(h+1)^2*
        ((∑i∈during a b,positive T w i (lo i.castSucc) hi)+
         (∑i∈during a b,((rowHits T w i (lo i.castSucc) hi).toFinset∩Gap.receiverSet T w i).card)+1)+
        (∑i∈during a b,(rowHits T w i (lo i.castSucc) hi).length)) := by
  obtain ⟨H,cuts,states,real,_⟩:=P.extract
  have first : phaseDate a b 0=a := by
    rw [phaseDate,min_eq_right (Fin.zero_le b),max_eq_left (Fin.zero_le a)]
  have start:H.state 0=clip (lo a) hi (splaySeq T w a):=by rw [states,cuts,first]
  have eligible:H.Singles f:=by
    intro i x sr p pm eq
    obtain ⟨wx,im,low,high⟩:=SweepRow.original_source (real i) sr
    have clock:=((phase_ends P.ordered i).1 im).1
    rw [cuts,clock] at low
    rw [start] at pm
    rw [←wx] at eq ⊢
    exact single i im low high p pm eq
  simpa only [start] using H.word_logarithmic P cuts states real active f mono eligible h

#print axioms Proper.logarithmic
end
end SplayLaminar.Packet
