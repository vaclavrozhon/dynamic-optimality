import SplayLaminar.HarmonicFarRow
import SplayLaminar.PacketFarVolume

namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayTraversal.Physical SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Boolean far contacts from literal capped potentials at all dyadic
scales. The cost of starting a color is proportional to the number of
scales, regardless of its underlying population. -/
theorem Sweep.harmonic_far {n hi:Nat} {lo : Fin (n+1)→Nat} {a b:Fin (n+1)} {T:BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (H:Sweep n hi) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (f:Nat→Nat) (mono:Monotone f) (C:Finset Nat) (palette:∀y∈(H.state 0).inorder,f y∈C) (h:Nat) :
    2^h*H.farCells f ≤ 2^h*(36*(h+1)*C.card+124*H.positives+24*H.farFees T w)+2*H.farVolume := by
  let hold:=fun t=>harmonicReserve f C h T w t (lo t) hi
  let cost:=fun i:Fin n=>2^h*(colors f (H.step i).farVisits).card
  let receipt:=fun i:Fin n=>((H.step i).farVisits.toFinset∩Gap.receiverSet T w i).card
  let charge:=fun i:Fin n=>2^h*(124*(H.step i).positiveRows+24*receipt i)+2*(H.step i).farVisits.length
  have step (i:Fin n) (im:i∈during a b):cost i+hold i.succ≤hold i.castSucc+charge i := by
    have floor:H.cut i.castSucc=lo i.castSucc:=(cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
    have far:=(real i).farVisits
    have src:=(real i).source
    conv at far => rhs;rw [floor]
    conv at src => rhs;rw [floor]
    by_cases right:hi<w i
    · have fr:(H.step i).farVisits=rowHits T w i (lo i.castSucc) hi:=by simpa [im,right,rowHits] using far
      have zero:(H.step i).paidOwn=0:=by simp [SweepRow.own_eq,src,right.not_ge]
      have cover (y) (hit:y∈rowHits T w i (lo i.castSucc) hi):f y∈C :=
        palette _ ((H.inventory _ _).1 ((H.step i).far_present (fr ▸ hit))).1
      have actual:=harmonic_far_row f mono C h w P.bst P.has P.inj (P.bounds i im) i right (P.active i im right) cover
      simpa only [cost,hold,charge,receipt,fr,SweepRow.positiveRows,zero,zero_add,P.outside i im (.inr right),
        localReceipts,positive] using actual
    · have fr:(H.step i).farVisits=[]:=by simpa [im,right] using far
      by_cases low:w i<lo i.castSucc
      · have quiet_ (K:Nat):=quiet f C K w P.bst P.has i (P.bounds i im) (Or.inl low) (P.low i im low)
        have bill:=Nat.mul_le_mul_left 12 (combined_weak h quiet_)
        have out:=P.outside i im (Or.inl low)
        have pure:hold i.succ≤hold i.castSucc:=by simpa only [hold,harmonicReserve,out] using bill
        have off:cost i=0:=by simp [cost,fr,colors]
        omega
      · have lx:=Nat.le_of_not_gt low
        have xh:=Nat.le_of_not_gt right
        have yes:(H.step i).paidOwn=1:=by simp [SweepRow.own_eq,src,im,lx,xh]
        obtain ⟨m,pre,post,_⟩:=actual_own_tape _ (seq_bst P.bst _ _) (seq_member (P.has i) _ _) xh
        have bill:=harmonic_own w P.bst P.has f C h i lx xh m pre (by simpa only [splaySeq_succ] using post)
        have pay:120*2^h≤charge i:=by simp [charge,SweepRow.positiveRows,receipt,fr,yes];omega
        have pure:hold i.succ≤hold i.castSucc+120*2^h:=by simpa only [hold,P.inside i im lx xh] using bill
        have off:cost i=0:=by simp [cost,fr,colors]
        omega
  have tally := time_telescope cost charge hold a b P.ordered step
  have start := harmonic_initial f C h T w a (lo a) hi
  change hold a≤_ at start
  have allRows : (∑i,cost i)=∑i∈during a b,cost i := by
    symm
    apply Finset.sum_subset_zero_on_sdiff (subset_univ _) _ (by intros;rfl)
    intro i outside
    have no := (mem_sdiff.1 outside).2
    simp [cost,(real i).farVisits,no,colors]
  have expenses:=Finset.sum_le_univ_sum_of_nonneg (s:=during a b) (f:=charge) (fun i=>Nat.zero_le _)
  have total: (∑i,cost i)≤36*2^h*((h+1)*C.card)+∑i,charge i := by rw [allRows];omega
  simp only [cost,charge,receipt,sum_add_distrib,←mul_sum] at total
  unfold Sweep.farCells Sweep.positives Sweep.farFees Sweep.farVolume
  nlinarith only [total]

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.harmonic_far
