import SplayLaminar.PacketPhysical

/-! Cost of monotone rank groups in a genuine proper arm of ordinary Splay.
All inputs refer to the original word and its ordinary tree states. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

variable {n hi : Nat}

theorem Proper.cubic {lo:Fin (n+1)→Nat} {a b:Fin (n+1)} {T:BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b)
    (active:∀i∈during a b,lo i.castSucc≤w i→w i≤hi→∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (f:Nat→Nat) (mono:Monotone f)
    (single:∀i∈during a b,lo i.castSucc≤w i→w i≤hi→
      ∀p∈(clip (lo a) hi (splaySeq T w a)).inorder,f p=f (w i)→p=w i)
    (t:Nat) (pos:1≤t) :
    t*(∑i∈during a b,(colors f (rowHits T w i (lo i.castSucc) hi)).card) ≤
      physicalConstant*(t^4*((palette (clip (lo a) hi (splaySeq T w a)) f).card+1)+t^2*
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
  simpa only [start] using H.word_cubic P cuts states real active f mono eligible t pos

#print axioms Proper.cubic
end
end SplayLaminar.Packet
