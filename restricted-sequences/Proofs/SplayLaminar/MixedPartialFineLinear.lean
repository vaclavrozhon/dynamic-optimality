import SplayLaminar.MixedFineDefinition
import SplayLaminar.MixedPartialFineLeaves
import SplayLaminar.MixedPartialFineReceipts
import SplayLaminar.MixedPartialFineDef
import SplayLaminar.SparseGeometricColors

/-! The tunable fine-cell bill on the actual mixed DFS, summed over its
geometric upper pieces. Each fresh rank is counted in its original row. -/
namespace SplayLaminar.Mixed.PartialExecution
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

def coreFine (E:SplayLaminar.Mixed.PartialExecution) (p:Geometric.Piece):=∑i∈E.skeleton.pieceRows p.top,(E.coreColors p.top i).card

theorem piece_fine_estimate (E:SplayLaminar.Mixed.PartialExecution) {p:Geometric.Piece}
    (ok:Geometric.Correct E.input p) (h:Nat) :
    2^h*(E.coreFine p) ≤ price h*((Retained.keys p.top).card+(E.skeleton.pieceRows p.top).card+
        (∑i∈E.skeleton.pieceRows p.top,(Gap.receiverSet E.initial E.word i).card)) +
      (2048*logConstant)*(∑i∈E.skeleton.pieceRows p.top,(E.truePath i).length) := by
  have pos:0<(Retained.keys p.top).card := by
    apply card_pos.2
    cases eq:p.top with
    | nil=>exact (ok.live eq).elim
    | node x l r=>exact ⟨x,keys_mem.2 .here⟩
  have fr:=(ok.forks)
  exact scalar pos (by change (forksOf p.top).card+1≤1024;change (forksOf p.top).card<1024 at fr;omega)
    (E.all_leaf_bill ok.whole ok.kept h)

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


theorem core_unabsorbed (E:SplayLaminar.Mixed.PartialExecution) (h:Nat) :
    2^h*((Geometric.all E.input).map E.coreFine).sum≤17*price h*(E.dates+E.footprint.card)+
      (2048*logConstant)*E.visits := by
  let H:=E.skeleton
  have result:=collect (Geometric.all E.input) E.coreFine (fun p=>(Retained.keys p.top).card)
    (fun p=>(H.pieceRows p.top).card) (fun p=>∑i∈H.pieceRows p.top,(Gap.receiverSet E.initial E.word i).card)
    (fun p=>∑i∈H.pieceRows p.top,(E.truePath i).length) (2^h) (price h) (2048*logConstant)
    (fun p pm=>E.piece_fine_estimate (Geometric.parts_spec _ _ (Geometric.all_cap _) pm).1 h)
  have num: ((Geometric.all H.input).map (fun p=>(H.pieceRows p.top).card)).sum=H.dates:=by
    simpa using H.piece_partition (fun _=>1)
  rw [H.piece_pop,num,H.piece_partition,H.piece_partition] at result
  have rest : (∑i:Fin E.dates,(Gap.receiverSet E.initial E.word i).card)≤15*E.dates+4*E.footprint.card:=
    E.physical_receivers_sum
  apply result.trans
  unfold visits
  apply Nat.add_le_add_right
  calc
    _ ≤ price h*(17*(E.dates+E.footprint.card)):= Nat.mul_le_mul_left _ ((Nat.add_le_add_left rest (E.dates+E.dates)).trans (by omega))
    _ = _ := by ring

private theorem compare (E:SplayLaminar.Mixed.PartialExecution) (pos:0<E.dates) {p:Geometric.Piece}
    (ok:Geometric.Correct E.input p) : E.projectedFine pos p ≤3*E.coreFine p := by
  unfold projectedFine coreFine
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply SplayLaminar.Preorder.PartialExecution.fixed_palette (E.project_mono pos)
  intro a am
  obtain ⟨t,ht,e⟩:=E.skeleton.query_date (ok.whole.key_mem (ok.kept.retains (keys_mem.1 am)))
  let d:Fin E.dates:=⟨t,ht⟩
  have eq:E.word d=a:=e
  exact eq ▸ E.project_fixed pos d

/-- A common tunable price for arbitrary ambient dictionaries, using only
names actually encountered by real searches and the original query ranks. -/
theorem projected_fine_sum (e:Nat) : ∃D:Nat,∀(E:SplayLaminar.Mixed.PartialExecution) (pos:0<E.dates),
    e*((Geometric.all E.input).map (E.projectedFine pos)).sum≤D*(E.dates+E.footprint.card)+E.visits := by
  let h:=Nat.clog 2 (3*e*(2048*logConstant))
  let d:=2^h
  have dp:0<d:=by dsimp [d];positivity
  have den:3*e*(2048*logConstant)≤d:=Nat.le_pow_clog (by decide) _
  refine ⟨17*(3*e)*price h,?_⟩
  intro E pos
  let K:=((Geometric.all E.input).map E.coreFine).sum
  let K':=((Geometric.all E.input).map (E.projectedFine pos)).sum
  let V:=E.visits
  let F:=E.dates+E.footprint.card
  have sum (xs:List Geometric.Piece)(inside:∀p∈xs,p∈Geometric.all E.input):
      (xs.map (E.projectedFine pos)).sum≤3*(xs.map E.coreFine).sum := by
    induction xs with
    | nil=>simp
    | cons a xs ih=>
      have first:=E.compare pos (Geometric.parts_spec _ _ (Geometric.all_cap _) (inside a (.head _))).1
      have rest:=ih (fun y ym=>inside y (.tail _ ym))
      simpa only [List.map_cons,List.sum_cons,Nat.mul_add] using Nat.add_le_add first rest
  have comparison:K'≤3*K:=sum _ (fun _ m=>m)
  have raw:d*K≤17*price h*F+2048*logConstant*V:=E.core_unabsorbed h
  apply Nat.le_of_mul_le_mul_left (c:=d) _ dp
  change d*(e*K')≤d*((17*(3*e)*price h)*F+V)
  calc
    d*(e*K')≤d*(e*(3*K)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ comparison)
    _=(3*e)*(d*K):=by ring
    _≤(3*e)*(17*price h*F+2048*logConstant*V):=Nat.mul_le_mul_left _ raw
    _=(17*(3*e)*price h)*F + (3*e*(2048*logConstant))*V:=by ring
    _≤d*((17*(3*e)*price h)*F)+d*V:=Nat.add_le_add
      (Nat.le_mul_of_pos_left _ dp) (Nat.mul_le_mul_right _ den)
    _=_:=by ring

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.projected_fine_sum
