import SplayTraversal.LossWinner
import SplayLaminar.MixedExecution

namespace SplayLaminar.Mixed.Execution
open SplayLaminar.Preorder SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
variable (H:SplayLaminar.Mixed.Execution)

structure Recontact (i j:Fin H.dates) (y:Nat) : Prop where
  lt : i<j
  first : y∈(H.atDate i.val).hits
  second : y∈(H.atDate j.val).hits
  missed : ∀k:Fin H.dates,i<k→k<j→y∉(H.atDate k.val).hits

def Lost (i:Fin H.dates) (y:Nat) : Prop :=
  y∈Date.losses (descend (H.atDate i.val).state (H.word i)).2

def WallBelow (i j:Fin H.dates) : Prop :=
  H.word i<H.word j ∧ ∀k:Fin H.dates,k<j→H.word i<H.word k→H.word k<H.word j→False

def WallAbove (i j:Fin H.dates) : Prop :=
  H.word j<H.word i ∧ ∀k:Fin H.dates,k<j→H.word j<H.word k→H.word k<H.word i→False

def lossReceipts (j : Fin H.dates) : Finset Nat := by
  classical
  exact (H.freshNames j).filter (fun y=>∃i:Fin H.dates,H.Recontact i j y ∧ H.Lost i y)

variable {H}
theorem Recontact.frozen {i j:Fin H.dates} {y:Nat} (hx:H.Recontact i j y)
    {l r:BinaryTree Nat} (whole:WholeSubtree (.node y l r) (splay (H.atDate i.val).state (H.word i))) :
    (∀k:Fin H.dates,i<k→k<j→H.word k∉(.node y l r:BinaryTree Nat)) ∧
     H.word j∈(.node y l r:BinaryTree Nat) := by
  let T:=fun s:Fin (H.dates+1)=>splaySeq H.initial H.word s
  have start:WholeSubtree (.node y l r) (T i.succ):=by
    dsimp only [T]
    rw [splaySeq_succ,←H.state_agrees i]
    exact whole
  have member (k:Fin H.dates) : H.word k∈H.initial:= (H.same _).2 (request_in (H.row_mem k.isLt))
  have remains (s:Fin (H.dates+1)) (lower:i.succ ≤ s) (upper:s ≤ j.castSucc) :
        WholeSubtree (.node y l r) (T s):=by
    induction s using Fin.induction with
    | zero=>have bad:i.val+1 ≤ 0:=lower;omega
    | succ k ih=>
      rcases lower.eq_or_lt with eq|lt
      · exact eq ▸ start
      · have prev:i.succ ≤ k.castSucc:=show i.val+1 ≤ k.val from Nat.le_of_lt_succ lt
        have sub:=ih prev ((show k.castSucc ≤ k.succ from Nat.le_succ _).trans upper)
        have miss:=hx.missed k (show i<k from prev) (show k<j from upper)
        change y∉visited (H.atDate k.val).state (H.word k) at miss
        rw [H.state_agrees] at miss
        dsimp only [T]
        rw [splaySeq_succ]
        exact ordinary_frozen (seq_bst H.initialBST _ _) (seq_member (member k) _ _) sub
          (fun inside=>miss ((hit_root_iff (seq_bst H.initialBST _ _) (seq_member (member k) _ _) sub).2 inside))
  have row (k:Fin H.dates) (ik:i<k) (kj:k ≤ j) :
      y∈(H.atDate k.val).hits ↔ H.word k∈(.node y l r:BinaryTree Nat):=by
    change y∈visited (H.atDate k.val).state (H.word k) ↔ _
    rw [H.state_agrees]
    exact hit_root_iff (seq_bst H.initialBST _ _) (seq_member (member k) _ _) (remains k.castSucc ik kj)
  exact ⟨fun k ik kj m=>hx.missed k ik kj ((row k ik kj.le).2 m),(row j hx.lt le_rfl).1 hx.second⟩

theorem Recontact.winner_wall {i j:Fin H.dates} {y:Nat} (hx:H.Recontact i j y)
    (fresh:¬ H.old j.val y) (winner:¬H.Lost i y) : H.WallBelow i j ∨ H.WallAbove i j := by
  have notOld:¬H.old i.val y:=fun ⟨k,ki,eq⟩=>fresh ⟨k,ki.trans hx.lt,eq⟩
  have donor: y∈(H.row i.val).tree:=(H.fresh_iff i.isLt hx.first).1 notOld
  have recvr: y∈(H.row j.val).tree:=(H.fresh_iff j.isLt hx.second).1 fresh
  have both:=(H.after hx.lt j.isLt).2 y donor recvr
  have source (k:Fin H.dates) : H.word k∈H.input:=request_in (H.row_mem k.isLt)
  have inside (k:Fin H.dates) : H.word k∈(H.atDate i.val).state:=by
    rw [H.state_agrees]
    exact seq_member ((H.same _).2 (source k)) _ _
  have betweenI {k:Fin H.dates} (bet:min (H.word i) (H.word j) ≤ H.word k)
      (top:H.word k ≤ max (H.word i) (H.word j)) : H.word k∈(H.row i.val).tree:=
    Date.interval_subtree (request_branch (H.row_mem i.isLt)) H.inputBST (request_key _) (both.key_mem (request_key _)) (source k) bet top
  have betweenJ {k:Fin H.dates} (bet:min y (H.word j) ≤ H.word k)
      (top:H.word k ≤ max y (H.word j)) : H.word k∈(H.row j.val).tree:=
    Date.interval_subtree (request_branch (H.row_mem j.isLt)) H.inputBST recvr (request_key _) (source k) bet top
  have ne:y≠H.word i:=fun eq=>fresh ⟨i.val,hx.lt,eq.symm⟩
  obtain ⟨l,r,sub,left,right⟩:=Transfer.winner_interval (H.native_bst i.isLt) (H.native_has i.isLt) hx.first ne winner
  obtain ⟨past,_⟩:=hx.frozen sub
  have barrier:= (H.after hx.lt j.isLt).1
  change H.word i∉(H.row j.val).tree at barrier
  rcases lt_or_gt_of_ne ne with lower|upper
  · right
    have side:H.word j<H.word i:=by
      apply lt_of_not_ge
      intro opp
      exact barrier (betweenJ (k:=i) (by omega) (by omega))
    refine ⟨side,?_⟩
    intro k kj jk ki
    rcases lt_trichotomy k i with prior|rfl|later
    · exact (H.after prior i.isLt).1 (betweenI (k:=k) (by omega) (by omega))
    · omega
    · by_cases yk:y ≤ H.word k
      · exact past k later kj (right _ (inside k) yk ki)
      · exact (H.after kj j.isLt).1 (betweenJ (k:=k) (by omega) (by omega))
  · left
    have side:H.word i<H.word j:=by
      apply lt_of_not_ge
      intro opp
      exact barrier (betweenJ (k:=i) (by omega) (by omega))
    refine ⟨side,?_⟩
    intro k kj ik kJ
    rcases lt_trichotomy k i with prior|rfl|later
    · exact (H.after prior i.isLt).1 (betweenI (k:=k) (by omega) (by omega))
    · omega
    · by_cases ky:H.word k ≤ y
      · exact past k later kj (left _ (inside k) ik ky)
      · exact (H.after kj j.isLt).1 (betweenJ (k:=k) (by omega) (by omega))

end
end SplayLaminar.Mixed.Execution
#print axioms SplayLaminar.Mixed.Execution.Recontact.winner_wall
