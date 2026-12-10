import SplayLaminar.PacketNearMeter
import SplaySplit.PerturbedLossCensus
import SplaySplit.PerturbedSweepMeters
import SplayLaminar.PacketMarkedFar
import SplayLaminar.PassiveClip

namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.GapProjection (SparseArm Covers)
open SplayLaminar.Packet
noncomputable section

private theorem sparse_append {Z S:Finset Nat} {cap : Nat} {v w t:DequeSplay.Tree} {q r g h:Nat}
    (a:SparseArm Z S cap v w q r) (b:SparseArm Z S cap w t g h) :
    SparseArm Z S cap v t (q+g) (r+h) := by
  induction a with
  | stop=>simpa using b
  | passive m zero _ ih=>exact .passive m zero (ih b)
  | near m marked covers _ ih=>simpa only [Nat.add_assoc] using SparseArm.near m marked covers (ih b)
  | far m ord _ ih=>simpa only [Nat.add_assoc,Nat.zero_add] using SparseArm.far m ord (ih b)

private theorem sparse_prefix (T:BinaryTree Nat) (bst:T.IsBST) (Z S:Finset Nat) (cap hi:Nat)
    {a b:Nat} (ab:a≤b) : SparseArm Z S cap (clip a hi T) (clip b hi T) 0 0 := by
  induction b,ab using Nat.le_induction with
  | base=>exact .stop _
  | succ u hu ih=>
    apply (show ∀h:SparseArm Z S cap (clip u hi T) (clip (u+1) hi T) 0 0, _ from
      fun h=>sparse_append ih h)
    by_cases high:hi<u
    · rw [clip_void high,clip_void (high.trans (Nat.lt_succ_self _))]
      exact .stop _
    by_cases actual:u∈T
    · obtain ⟨m,left,right,zero⟩:=SplayLaminar.ArmWord.passive_at T bst actual (le_of_not_gt high)
      rw [←left,←right]
      exact .passive m zero (.stop _)
    · rw [←clip_skip T actual]
      exact .stop _

private theorem history_suffix {s t:DequeSplay.Tree} {a b:Nat} (h:SplayLaminar.ArmWord.History s t a b) :
    t.inorder <:+ s.inorder := by
  induction h with
  | nil=>rfl
  | next effect _ ih=>
    apply ih.trans
    cases effect with
    | near m=>exact ⟨[m.sourceName],m.inorder.symm⟩
    | far m=>rw [m.after_keys]

private theorem clip_suffix (T:BinaryTree Nat) (bst:T.IsBST) {lo x hi:Nat} (lx:lo≤x) :
    (clip x hi T).inorder <:+ (clip lo hi T).inorder := by
  obtain ⟨_,h,_⟩:=SplayLaminar.ArmWord.retire_batch T bst lx
  exact history_suffix h

private theorem suffix_covers {Z S:Finset Nat} {a b:List Nat} {cap:Nat}
    (h:Covers Z S (b++[cap])) (sub:a<:+b) : Covers Z S (a++[cap]) := by
  obtain ⟨q,rfl⟩:=sub
  intro l x y r eq mark
  exact h (q++l) x y r (by simp [List.append_assoc,←eq]) mark

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

def projectionSingles (Z:Finset Nat) (cap:Nat):SweepRow hi l l' t u→Nat
  | .own _ _ _ m ..=>SplayLaminar.GapProjection.nearSingles Z cap m
  | _=>0

def selectionLosses (S:Finset Nat):SweepRow hi l l' t u→Nat
  | .own _ _ _ m ..=>SplayLaminar.GapProjection.trackedLosses S m
  | _=>0

theorem suffix (r:SweepRow hi l l' t u):u.inorder <:+ t.inorder := by
  cases r with
  | idle=>rfl
  | far m=>rw [m.after_keys]
  | own x T m bst has lx hx s eq tape=>
    apply List.IsSuffix.trans (show m.after.inorder <:+ m.before.inorder from ⟨[m.sourceName],m.inorder.symm⟩)
    rw [eq]
    exact clip_suffix T bst lx

theorem project_row (r:SweepRow hi l l' t u) (Z S:Finset Nat) (cap:Nat)
    (ord:t.Ordered) (cover:Covers Z S (t.inorder++[cap])) (picked:∀ x,r.source=some x→x∈S) :
    SparseArm Z S cap t u
      (r.paidOwn+r.projectionSingles Z cap+(colors (SplayLaminar.GapProjection.fineColor Z) r.farVisits).card)
      (r.selectionLosses S) := by
  cases r with
  | idle=>simpa [paidOwn,projectionSingles,selectionLosses,farVisits,colors] using
      (SparseArm.stop (Z:=Z) (S:=S) (cap:=cap) _)
  | far m=>
    have shape:((SplayLaminar.GapProjection.farNames m).map (SplayLaminar.GapProjection.fineColor Z)).toFinset=
        colors (SplayLaminar.GapProjection.fineColor Z) (contacts m):=by ext y;simp [far_names_contacts,colors]
    simpa [paidOwn,projectionSingles,selectionLosses,farVisits,shape] using
      (SparseArm.far (Z:=Z) (S:=S) (cap:=cap) m ord (SparseArm.stop _))
  | own x T m bst has lx xh src shape tape=>
    have cut:(m.before.inorder <:+ (clip l hi T).inorder):=by rw [shape];exact clip_suffix T bst lx
    have allowed:=suffix_covers cover cut
    have here:m.sourceName∈S:=picked _ (by simp [source,ownMatch])
    have tail:=SparseArm.near m here allowed (SparseArm.stop (Z:=Z) (S:=S) (cap:=cap) _)
    have prior:=sparse_prefix T bst Z S cap hi lx
    rw [←shape] at prior
    simpa [paidOwn,projectionSingles,selectionLosses,farVisits,colors] using sparse_append prior tail
end SweepRow

namespace Sweep
variable {n hi:Nat} (H:Sweep n hi)

theorem suffix_initial (i:Fin (n+1)) : (H.state i).inorder <:+ (H.state 0).inorder := by
  induction i using Fin.induction with
  | zero=>rfl
  | succ i ih=>exact (H.step i).suffix.trans ih

private def beforeSum (c:Fin n→Nat) (i:Fin (n+1)) :=
  ∑ j:Fin n,if j.val < i.val then c j else 0

private theorem before_next (c:Fin n→Nat) (i:Fin n) :
    beforeSum c i.succ=beforeSum c i.castSucc+c i := by
  unfold beforeSum
  have eq (j:Fin n): (if j.val < i.succ.val then c j else 0)=
      (if j.val < i.castSucc.val then c j else 0)+(if j=i then c i else 0):=by
    by_cases h:j=i
    · subst j;simp
    have ne:=Fin.val_ne_of_ne h
    simp only [Fin.val_succ,Fin.val_castSucc,h,ite_false,add_zero]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun j _=>eq j),Finset.sum_add_distrib]
  simp

theorem project (Z S:Finset Nat) (cap:Nat) (cover:Covers Z S ((H.state 0).inorder++[cap]))
    (picked:∀i x,(H.step i).source=some x→x∈S) :
    SparseArm Z S cap (H.state 0) (H.state (Fin.last n))
      (∑i:Fin n,((H.step i).paidOwn+(H.step i).projectionSingles Z cap+
        (colors (SplayLaminar.GapProjection.fineColor Z) (H.step i).farVisits).card))
      (∑i:Fin n,(H.step i).selectionLosses S) := by
  let cost:=fun i:Fin n=>(H.step i).paidOwn+(H.step i).projectionSingles Z cap+
      (colors (SplayLaminar.GapProjection.fineColor Z) (H.step i).farVisits).card
  let loses:=fun i:Fin n=>(H.step i).selectionLosses S
  have run (v:Fin (n+1)):SparseArm Z S cap (H.state 0) (H.state v)
      (beforeSum cost v) (beforeSum loses v):=by
    induction v using Fin.induction with
    | zero=>simpa [beforeSum] using SparseArm.stop (Z:=Z) (S:=S) (cap:=cap) (H.state 0)
    | succ i ih=>
      rw [before_next,before_next]
      exact sparse_append ih ((H.step i).project_row Z S cap (H.ordered _) (suffix_covers cover (H.suffix_initial _)) (picked i))
  simpa [beforeSum,cost,loses,Fin.isLt] using run (Fin.last n)

def marked (S:Finset Nat) (cap:Nat) :=
  insert cap (SplayLaminar.GapProjection.nextMarks S ((H.state 0).inorder++[cap]))

theorem marked_cover (S:Finset Nat) (cap:Nat) :
    Covers (H.marked S cap) S ((H.state 0).inorder++[cap]) := by
  intro p a b q h s
  have pair:=SplayLaminar.GapProjection.nextMarks_covers S _ p a b q h s
  exact ⟨mem_insert_of_mem pair.1,mem_insert_of_mem pair.2⟩

theorem marked_size (S:Finset Nat) (cap:Nat) (bound:∀y∈(H.state 0).inorder,y<cap) :
    (H.marked S cap).card≤2*S.card+1 := by
  have ord:((H.state 0).inorder++[cap]).Pairwise (·<·):=List.pairwise_append.2
    ⟨H.init,by simp,fun y ym z zm=>List.mem_singleton.1 zm ▸ bound y ym⟩
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (SplayLaminar.GapProjection.nextMarks_size S _ (ord.imp (fun h=>Nat.ne_of_lt h))) 1)

def sparseConstant := Classical.choose SplayLaminar.GapProjection.sparse_uniform

theorem selected_sparse (f:Nat→Nat) (cap:Nat) (upper:∀y∈(H.state 0).inorder,y<cap) :
    let S:=H.selected f
    let Z:=H.marked S cap
    (∑i,(H.step i).selectionLosses S) ≤
      sparseConstant*(2*Z.card+ (∑i,(H.step i).paidOwn)+ (∑i,(H.step i).projectionSingles Z cap)+ H.farCells (SplayLaminar.GapProjection.fineColor Z)) := by
  have uniform:=Classical.choose_spec SplayLaminar.GapProjection.sparse_uniform
  dsimp only
  let S:=H.selected f
  let Z:=H.marked S cap
  have ord:((H.state 0).inorder++[cap]).Pairwise (·<·):=List.pairwise_append.2
    ⟨H.init,by simp,fun y ym z zm=>List.mem_singleton.1 zm ▸ upper y ym⟩
  have picked (i:Fin n) (x:Nat) (op:(H.step i).source=some x): x∈S:=by
    exact mem_union_right _ (mem_biUnion.2 ⟨i,mem_univ _,by simp [op]⟩)
  have run:=H.project Z S cap (H.marked_cover S cap) picked
  have bound:=uniform Z S cap (mem_insert_self ..) _ _ _ _ run ord
  simpa [sparseConstant,Z,S,farCells,Finset.sum_add_distrib,Nat.add_assoc] using bound

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.selected_sparse
