import SplayLaminar.PacketWord
import SplayLaminar.PacketRefinement

namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical (InComponent seq_bst seq_member)
noncomputable section
attribute [local instance] Classical.propDecidable

theorem SweepRow.far_present {hi l l' : Nat} {t u : Tree} (r : SweepRow hi l l' t u) {y : Nat}
    (seen:y∈r.farVisits) : y∈t.inorder := by
  cases r with
  | idle=>contradiction
  | own=>contradiction
  | far m=>
    apply (spine_members _).2 y
    rw [contour_before]
    exact List.mem_append_left _ seen

def farTariff {n : Nat} (K : Nat) (T : BinaryTree Nat) (w : Fin n→Nat)
    (i : Fin n) (l hi : Nat) :=
  if hi<w i then
    (K+1)*(7*positive T w i l hi+(localReceipts T w i l hi).card)+2*(rowHits T w i l hi).length
  else if l≤w i then (K+1)*5 else 0

/-- On the actual sweep, the bound is simultaneous over all fixed colors,
including later choices of the marked gaps. It charges only actual original
contacts, true singleton-wall recipients, and own rows in the phase. -/
theorem Sweep.far_tariff {n hi : Nat} (H : Sweep n hi) (f : Nat→Nat) (mono : Monotone f)
    (C : Finset Nat) (K : Nat) (T : BinaryTree Nat) (w : Fin n→Nat) (bst:T.IsBST)
    (has : ∀i,w i∈T) (inj : Function.Injective w) (lo : Fin (n+1)→Nat)
    (a b : Fin (n+1)) (ab : a≤b) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (bounds : ∀i∈during a b,lo i.castSucc≤hi)
    (low : ∀i∈during a b,w i<lo i.castSucc→ rowHits T w i (lo i.castSucc) hi=[])
    (outside : ∀i∈during a b,(w i<lo i.castSucc∨hi<w i)→lo i.succ=lo i.castSucc)
    (inside : ∀i∈during a b,lo i.castSucc≤w i→w i≤hi→lo i.succ=w i+1)
    (active : ∀i∈during a b,hi<w i→∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y)
    (palette : ∀y∈(H.state 0).inorder,f y∈C) :
    (K+1)*(∑i,(colors f (H.step i).farVisits).card) ≤
      (K+1)*(3*(C.card*K))+∑i∈during a b,farTariff K T w i (lo i.castSucc) hi := by
  let cost:=fun i : Fin n=>if hi<w i then price f K (Arm.farSet (clip (lo i.castSucc) hi
    (splaySeq T w i.castSucc))) (rowHits T w i (lo i.castSucc) hi) else 0
  have on (i : Fin n) (im:i∈during a b) (right:hi<w i) :
      (H.step i).farVisits=rowHits T w i (lo i.castSucc) hi := by
    rw [(real i).farVisits,ite_eq_left ⟨im,right⟩,cuts,(phase_ends ab i).1 im |>.1]
    rfl
  have cover (i : Fin n) (im:i∈during a b) (right:hi<w i) (y) (hit:y∈rowHits T w i (lo i.castSucc) hi) : f y∈C := by
    apply palette y
    exact ((H.inventory i.castSucc y).1 ((H.step i).far_present ((on i im right).symm ▸ hit))).1
  have near (i : Fin n) (im : i∈during a b) (lower:lo i.castSucc≤w i) (upper:w i≤hi) :
      lo i.succ=w i+1 ∧ ∃m:NearMatch,m.before=clip (w i) hi (splaySeq T w i.castSucc) ∧
        m.after=clip (w i+1) hi (splaySeq T w i.succ) := by
    obtain ⟨m,pre,post,_⟩:=actual_own_tape _ (seq_bst bst _ _) (seq_member (has i) _ _) upper
    exact ⟨inside i im lower upper,m,pre,by simpa only [splaySeq_succ] using post⟩
  have paid:=proper_far f mono C K w bst has inj lo a b ab bounds active cover low outside near
  have each (i : Fin n) : (colors f (H.step i).farVisits).card ≤ if i∈during a b then cost i else 0 := by
    by_cases im:i∈during a b
    · by_cases right:hi<w i
      · rw [on i im right,ite_eq_left im]
        simpa [cost,right] using boolean_le_price f K (Arm.farSet (clip (lo i.castSucc) hi (splaySeq T w i.castSucc)))
          (rowHits T w i (lo i.castSucc) hi)
      · simp [(real i).farVisits,im,right,cost,colors]
    · simp [(real i).farVisits,im,colors]
  have summed:=Finset.sum_le_sum (s:=univ) (fun i _=>each i)
  rw [←Finset.sum_filter] at summed
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at summed
  exact (Nat.mul_le_mul_left (K+1) summed).trans paid

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.far_tariff
