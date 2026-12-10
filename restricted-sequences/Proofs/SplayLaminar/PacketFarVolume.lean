import SplayLaminar.PacketFarBill

namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical (InComponent)
noncomputable section
attribute [local instance] Classical.propDecidable

variable {n hi : Nat}

structure Proper (T : BinaryTree Nat) (w : Fin n→Nat) (lo : Fin (n+1)→Nat)
    (hi : Nat) (a b : Fin (n+1)) : Prop where
  bst : T.IsBST
  has : ∀i,w i∈T
  inj : Function.Injective w
  ordered : a≤b
  bounds : ∀i∈during a b,lo i.castSucc≤hi
  low : ∀i∈during a b,w i<lo i.castSucc → rowHits T w i (lo i.castSucc) hi=[]
  outside : ∀i∈during a b,(w i<lo i.castSucc∨hi<w i)→lo i.succ=lo i.castSucc
  inside : ∀i∈during a b,lo i.castSucc≤w i→w i≤hi→lo i.succ=w i+1
  active : ∀i∈during a b,hi<w i→∀y∈rowHits T w i (lo i.castSucc) hi,InComponent w i y

namespace SweepRow
variable {l l' : Nat} {t u : Tree}

def positiveRows (r : SweepRow hi l l' t u) := r.paidOwn+(if r.farVisits=[] then 0 else 1)

theorem own_eq (r : SweepRow hi l l' t u) : r.paidOwn=(if r.source=none then 0 else 1) := by
  cases r <;> simp [paidOwn,source,ownMatch]

end SweepRow

namespace Sweep
def farCells (H : Sweep n hi) (f : Nat→Nat) := ∑i,(colors f (H.step i).farVisits).card
def farVolume (H : Sweep n hi) := ∑i,(H.step i).farVisits.length
def positives (H : Sweep n hi) := ∑i,(H.step i).positiveRows
def farFees (H : Sweep n hi) (T : BinaryTree Nat) (w : Fin n→Nat) :=
  ∑i,((H.step i).farVisits.toFinset∩SplayTraversal.Physical.Gap.receiverSet T w i).card

theorem resets_le_colors (H : Sweep n hi) (f : Nat→Nat) (mono : Monotone f) :
    (∑i,(H.step i).chargedFar f)≤H.farCells f :=
  Finset.sum_le_sum (fun i _=>(H.step i).reset_le_visits (H.ordered _) f mono)

theorem far_bill {lo : Fin (n+1)→Nat} {a b : Fin (n+1)} {T : BinaryTree Nat} {w : Fin n→Nat}
    (P : Proper T w lo hi a b) (H : Sweep n hi) (cuts : ∀i,H.cut i=lo (phaseDate a b i))
    (real : ∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (f : Nat→Nat) (mono : Monotone f) (C : Finset Nat) (cover : ∀y∈(H.state 0).inorder,f y∈C) (K : Nat) :
    (K+1)*H.farCells f ≤ (K+1)*(3*(C.card*K)+7*H.positives+H.farFees T w)+2*H.farVolume := by
  let receipts:=fun i : Fin n=>((H.step i).farVisits.toFinset∩SplayTraversal.Physical.Gap.receiverSet T w i).card
  let row:=fun i : Fin n=>(K+1)*(7*(H.step i).positiveRows+receipts i)+2*(H.step i).farVisits.length
  have used:=H.far_tariff f mono C K T w P.bst P.has P.inj lo a b P.ordered cuts real
    P.bounds P.low P.outside P.inside P.active cover
  have one (i : Fin n) (im : i∈during a b) : farTariff K T w i (lo i.castSucc) hi≤row i := by
    have floor : H.cut i.castSucc=lo i.castSucc:=(cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
    have far:=(real i).farVisits
    have source:=(real i).source
    conv at far => rhs; rw [floor]
    conv at source => rhs; rw [floor]
    by_cases right:hi<w i
    · have fr:(H.step i).farVisits=rowHits T w i (lo i.castSucc) hi:=by simpa [im,right,rowHits] using far
      have zero:(H.step i).paidOwn=0:=by simp [SweepRow.own_eq,source,right.not_ge]
      simp [farTariff,right,row,SweepRow.positiveRows,receipts,fr,zero,positive,localReceipts]
    · have fr:(H.step i).farVisits=[]:=by simpa [im,right] using far
      by_cases inside:lo i.castSucc≤w i
      · have yes:(H.step i).paidOwn=1:=by simp [SweepRow.own_eq,source,im,inside,Nat.le_of_not_gt right]
        simp [farTariff,right,inside,row,receipts,SweepRow.positiveRows,yes,fr]
      · simp [farTariff,right,inside]
  have sum: (∑i∈during a b,farTariff K T w i (lo i.castSucc) hi)≤∑i,row i :=
    (Finset.sum_le_sum one).trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  have expand:(∑i,row i)=(K+1)*(7*H.positives+H.farFees T w)+2*H.farVolume := by
    simp only [row,positives,farFees,farVolume,receipts,Finset.mul_sum,Finset.sum_add_distrib,Nat.mul_add]
  exact (used.trans (Nat.add_le_add_left sum _)).trans_eq (by rw [expand];ring)

end Sweep

/-- A single fixed sweep serves all static colorings and thresholds. -/
theorem Proper.extract {T : BinaryTree Nat} {w : Fin n→Nat} {lo : Fin (n+1)→Nat}
    {a b : Fin (n+1)} (P : Proper T w lo hi a b) :
    ∃H:Sweep n hi,(∀i,H.cut i=lo (phaseDate a b i)) ∧
      (∀i,H.state i=clip (H.cut i) hi (splaySeq T w (phaseDate a b i))) ∧
      (∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b)) ∧
      ∀f,Monotone f→∀K,(K+1)*H.farCells f≤(K+1)*(3*((palette (H.state 0) f).card*K)+
        7*H.positives+H.farFees T w)+2*H.farVolume := by
  obtain ⟨H,c,s,real⟩:=word_sweep T w P.bst P.has lo a b P.ordered P.bounds P.low P.outside P.inside
  exact ⟨H,c,s,real,fun f mono K=>H.far_bill P c real f mono _ (fun y ym=>List.mem_toFinset.2
    (List.mem_map_of_mem ym)) K⟩

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Proper.extract
