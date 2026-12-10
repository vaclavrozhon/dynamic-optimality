import SplayLaminar.MixedPartialExecution
import SplayTraversal.LossWinner
import SplayTraversal.LossClock
import SplayTraversal.LossBracket

/-! Native consecutive contacts on an ordinary *partial* preorder. The source
vertices and the target names live in genuinely different dictionaries. -/
namespace SplayLaminar.Mixed.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (E:PartialExecution)

def Lost (i:Fin E.dates) (y:Nat) : Prop := y∈Date.losses (descend (E.queryState i) (E.word i)).2
def Won (i:Fin E.dates) (y:Nat) : Prop := y∈E.truePath i ∧ ¬E.Lost i y

structure Recontact (i j:Fin E.dates) (y:Nat) : Prop where
  lt : i<j
  first : y∈E.truePath i
  second : y∈E.truePath j
  missed : ∀ k:Fin E.dates,i<k → k<j → y∉E.truePath k

def lossReceipts (j:Fin E.dates) : Finset Nat :=
  (E.names j).filter (fun y=>∃i:Fin E.dates,E.Recontact i j y ∧ E.Lost i y ∧ E.Active i y)

variable {E}

theorem Recontact.frozen {i j:Fin E.dates} {y:Nat} (nx:E.Recontact i j y) {l r:BinaryTree Nat}
    (whole:WholeSubtree (.node y l r) (splay (E.queryState i) (E.word i))) :
    (∀k:Fin E.dates,i<k → k<j → E.word k∉(.node y l r:BinaryTree Nat)) ∧
    E.word j∈(.node y l r:BinaryTree Nat) := by
  let state:=splaySeq E.initial E.word
  have start:WholeSubtree (.node y l r) (state i.succ):=by
    change WholeSubtree _ (splaySeq _ _ _)
    rwa [splaySeq_succ]
  have remains (s:Fin (E.dates+1)) (lower:i.succ ≤ s) (upper:s ≤ j.castSucc) :
      WholeSubtree (.node y l r) (state s):=by
    induction s using Fin.induction with
    | zero => have no:i.val+1 ≤ 0:=lower;omega
    | succ k ih =>
      rcases lower.eq_or_lt with eq|lt
      · exact eq ▸ start
      · have prev:i.succ ≤ k.castSucc:=show i.val+1 ≤ k.val from Nat.le_of_lt_succ lt
        have sub:=ih prev ((show k.castSucc ≤ k.succ from Nat.le_succ _).trans upper)
        have miss:=nx.missed k (show i<k from prev) (show k<j from upper)
        change WholeSubtree _ (splaySeq _ _ _)
        rw [splaySeq_succ]
        exact ordinary_frozen (seq_bst E.initialBST _ _) (seq_member (E.present k) _ _) sub
          (fun inside=>miss ((hit_root_iff (seq_bst E.initialBST _ _) (seq_member (E.present k) _ _) sub).2 inside))
  have row (k:Fin E.dates) (ik:i<k) (kj:k ≤ j) :
      y∈E.truePath k ↔ E.word k∈(.node y l r:BinaryTree Nat) :=
    hit_root_iff (seq_bst E.initialBST _ _) (seq_member (E.present k) _ _) (remains k.castSucc ik kj)
  exact ⟨fun k ik kj inside=>nx.missed k ik kj ((row k ik kj.le).2 inside),(row j nx.lt le_rfl).1 nx.second⟩

theorem Recontact.same_gap {i j k l:Fin E.dates} {y t:Nat}
    (a:E.Recontact i j y) (b:E.Recontact k l y)
    (hi:i.val<t) (hj:t ≤ j.val) (hk:k.val<t) (hl:t ≤ l.val) : i=k ∧ j=l := by
  have ik : i=k := by
    rcases lt_trichotomy i k with before|eq|after
    · exact (a.missed k before (show k<j from hk.trans_le hj) b.first).elim
    · exact eq
    · exact (b.missed i after (show i<l from hi.trans_le hl) a.first).elim
  subst k
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j l with before|eq|after
  · exact (b.missed j a.lt before a.second).elim
  · exact eq
  · exact (a.missed l b.lt after b.second).elim

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.Recontact.frozen
