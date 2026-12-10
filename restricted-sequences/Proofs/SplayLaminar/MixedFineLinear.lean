import SplayLaminar.MixedFineDefinition
import SplayLaminar.MixedLeafCensus
import SplayLaminar.MixedCenterPayments

/-! The tunable fine-cell bill on the actual mixed DFS, summed over its
geometric upper pieces. Each fresh rank is counted in its original row. -/
namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder SplayLaminar.Preorder.Retained BinaryTree SplayTree SplayOrdinary
open SplayTraversal.Physical SplayTraversal.Fringe SplayLaminar.Packet Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private def price (h:Nat) := 1024*(3*2^h+8*logConstant*(2^h*(h+1)^3)+4*logConstant*(2^h*(h+1)^2))

private theorem scalar {g r b v K m h:Nat} (gp:1≤g) (mm:m≤1024)
    (raw:2^h*K ≤ m*(2^h*(2*g+1)+2*Center.pay h (2*g+1) r b v)) :
    2^h*K ≤ price h*(g+r+b)+(2048*logConstant)*v := by
  have old:=raw.trans (Nat.mul_le_mul_right _ mm)
  have g1:2*g+1≤3*(g+r+b):=by omega
  have g2:2*g+1+1≤4*(g+r+b):=by omega
  have r1:r+b+1≤2*(g+r+b):=by omega
  apply old.trans
  unfold Center.pay
  calc
    _ ≤ 1024*(2^h*(3*(g+r+b))+2*(logConstant*(2^h*(h+1)^3*(4*(g+r+b))+
              2^h*(h+1)^2*(2*(g+r+b))+v))):=by gcongr
    _ = _ := by unfold price; ring

theorem piece_fine_estimate (H:SplayLaminar.Mixed.Execution) {p:Geometric.Piece}
    (ok:Geometric.Correct H.input p) (h:Nat) :
    2^h*(H.fine p) ≤ price h*((Retained.keys p.top).card+(H.pieceRows p.top).card+
        (∑i∈H.pieceRows p.top,H.rcRow i)) +
      (2048*logConstant)*(∑i∈H.pieceRows p.top,H.physicalVolume i) := by
  have pos:0<(Retained.keys p.top).card := by
    apply card_pos.2
    cases eq:p.top with
    | nil=>exact (ok.live eq).elim
    | node x l r=>exact ⟨x,keys_mem.2 .here⟩
  have fr:=(ok.forks)
  exact scalar pos (by change (forksOf p.top).card+1≤1024;change (forksOf p.top).card<1024 at fr;omega)
    (H.all_leaf_bill ok.whole ok.kept h)

private theorem collect {α:Type} (xs:List α) (f g r b v:α→Nat) (d t U:Nat)
    (each:∀x∈xs,d*f x≤t*(g x+r x+b x)+U*v x) :
    d*(xs.map f).sum ≤t*((xs.map g).sum+(xs.map r).sum+(xs.map b).sum)+U*(xs.map v).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have first:=each x (.head _)
    have rest:=ih (fun y ym=>each y (.tail _ ym))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add] at *
    linarith only [first,rest]

theorem fine_unabsorbed (H:SplayLaminar.Mixed.Execution) (h:Nat) :
    2^h*((Geometric.all H.input).map H.fine).sum≤21*price h*H.dates+
      (2048*logConstant)*H.rowCost H.allRows := by
  have result:=collect (Geometric.all H.input) H.fine (fun p=>(Retained.keys p.top).card)
    (fun p=>(H.pieceRows p.top).card) (fun p=>∑i∈H.pieceRows p.top,H.rcRow i)
    (fun p=>∑i∈H.pieceRows p.top,H.physicalVolume i) (2^h) (price h) (2048*logConstant)
    (fun p pm=>H.piece_fine_estimate (Geometric.parts_spec _ _ (Geometric.all_cap _) pm).1 h)
  have num: ((Geometric.all H.input).map (fun p=>(H.pieceRows p.top).card)).sum=H.dates:=by
    simpa using H.piece_partition (fun _=>1)
  rw [H.piece_pop,num,H.piece_partition,H.piece_partition,H.piece_volume] at result
  apply result.trans
  have old: (∑i:Fin H.dates,H.rcRow i)≤19*H.dates:=H.full_receivers_sum
  calc
    _ ≤ price h*(21*H.dates)+(2048*logConstant)*H.rowCost H.allRows := by gcongr;omega
    _ = _ := by ring

/-- A single absolute price works for all prescribed BSTs and every
independent choice of the first daughter at each original fork. -/
theorem fine_sum (e:Nat) : ∃D:Nat,∀H:SplayLaminar.Mixed.Execution,
    e*((Geometric.all H.input).map H.fine).sum≤D*H.dates+H.rowCost H.allRows := by
  let h:=Nat.clog 2 (e*(2048*logConstant))
  let d:=2^h
  have dp:0<d:=by dsimp [d];positivity
  have den:e*(2048*logConstant)≤d:=Nat.le_pow_clog (by decide) _
  refine ⟨21*e*price h,?_⟩
  intro H
  let K:=((Geometric.all H.input).map H.fine).sum
  let V:=H.rowCost H.allRows
  have raw:d*K≤21*price h*H.dates+2048*logConstant*V:=H.fine_unabsorbed h
  have basic:1≤d:=dp
  apply Nat.le_of_mul_le_mul_left (c:=d) _ dp
  change d*(e*K)≤d*((21*e*price h)*H.dates+V)
  calc
    d*(e*K)=e*(d*K):=by ring
    _≤e*(21*price h*H.dates+2048*logConstant*V):=Nat.mul_le_mul_left _ raw
    _=(21*e*price h)*H.dates + (e*(2048*logConstant))*V:=by ring
    _≤d*((21*e*price h)*H.dates)+d*V:=Nat.add_le_add
      (by exact Nat.le_mul_of_pos_left _ dp) (Nat.mul_le_mul_right _ den)
    _=_:=by ring
end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.fine_sum
