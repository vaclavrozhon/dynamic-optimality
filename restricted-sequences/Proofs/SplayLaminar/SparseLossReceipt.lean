import SplayLaminar.SparseRetainedRestriction
import SplayTraversal.LossWinner
import SplayTraversal.LossClock
import SplayTraversal.LossBracket

/-! Native consecutive contacts on an ordinary *partial* preorder. The source
vertices and the target names live in genuinely different dictionaries. -/
namespace SplayLaminar.Preorder.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (E:PartialExecution)

def queryState (i:Fin E.dates) := splaySeq E.initial E.word i.castSucc
def truePath (i:Fin E.dates) := visited (E.queryState i) (E.word i)
def Lost (i:Fin E.dates) (y:Nat) : Prop := y∈Date.losses (descend (E.queryState i) (E.word i)).2
def Won (i:Fin E.dates) (y:Nat) : Prop := y∈E.truePath i ∧ ¬E.Lost i y

structure Recontact (i j:Fin E.dates) (y:Nat) : Prop where
  lt : i<j
  first : y∈E.truePath i
  second : y∈E.truePath j
  missed : ∀ k:Fin E.dates,i<k → k<j → y∉E.truePath k

def WallBelow (i j:Fin E.dates) : Prop :=
  E.word i < E.word j ∧ ∀k:Fin E.dates,k<j → E.word i < E.word k → E.word k < E.word j → False

def WallAbove (i j:Fin E.dates) : Prop :=
  E.word j < E.word i ∧ ∀k:Fin E.dates,k<j → E.word j < E.word k → E.word k < E.word i → False

variable {E}

theorem Recontact.active {i j:Fin E.dates} {y:Nat} (r:E.Recontact i j y)
    (atJ:InComponent E.word j y) : InComponent E.word i y :=
  contained_future_hits E.initialBST E.present E.skeleton.avoids231 E.skeleton.word_injective r.lt atJ r.first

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

/-- An active target last won on a wall of its current component. -/
theorem Recontact.winner_wall {i j:Fin E.dates} {y:Nat} (nx:E.Recontact i j y)
    (active:InComponent E.word j y) (winner:¬E.Lost i y) : E.WallBelow i j ∨ E.WallAbove i j := by
  have ij := hit_future_component E.initialBST E.present E.skeleton.avoids231
    E.skeleton.word_injective nx.lt active nx.first
  have neq := E.skeleton.word_injective.ne nx.lt.ne
  have ne:y≠E.word i := by
    intro eq
    subst y
    rcases lt_or_gt_of_ne neq with lo|hi
    · exact (lt_irrefl _) (active.1 i nx.lt lo)
    · exact (lt_irrefl _) (active.2 i nx.lt hi)
  obtain ⟨l,r,sub,left,right⟩:=Transfer.winner_interval (seq_bst E.initialBST _ _)
    (seq_member (E.present i) _ _) nx.first ne winner
  obtain ⟨past,_⟩:=nx.frozen sub
  rcases lt_or_gt_of_ne neq with low|high
  · left;refine ⟨low,?_⟩
    intro k kj ik kJ
    rcases lt_trichotomy k i with prior|rfl|later
    · exact (not_lt_of_ge (ij.2 k prior ik).le kJ)
    · omega
    · by_cases ky:E.word k ≤ y
      · exact past k later kj (left _ (seq_member (E.present k) _ _) ik ky)
      · have := active.1 k kj kJ;omega
  · right;refine ⟨high,?_⟩
    intro k kj jk ki
    rcases lt_trichotomy k i with prior|rfl|later
    · exact (not_lt_of_ge (ij.1 k prior ki).le jk)
    · omega
    · by_cases yk:y ≤ E.word k
      · exact past k later kj (right _ (seq_member (E.present k) _ _) yk ki)
      · have := active.2 k kj jk;omega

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
end SplayLaminar.Preorder.PartialExecution
#print axioms SplayLaminar.Preorder.PartialExecution.Recontact.winner_wall
