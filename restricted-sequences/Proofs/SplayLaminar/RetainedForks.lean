module
public import SplayLaminar.VisitCost
import all Solution.Ackermann
import Mathlib.Tactic

/-! The retained set may omit arbitrarily many complete input branches.
Its forks are exactly the retained vertices with a retained descendant
in both input daughters. The counting parameter is their actual number. -/
@[expose] public section
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset Classical Solution.Ackermann
noncomputable section
variable (H : Execution)

def Closed (R : Finset Nat) : Prop :=
  ∀q∈requests H.input,∀x∈R,x∈q.tree→q.key∈R

def isFork (R : Finset Nat) (q : Request) : Prop :=
  q.key∈R ∧ (∃x∈R,x∈q.left) ∧ ∃y∈R,y∈q.right

def forkNames (R : Finset Nat) : Finset Nat :=
  ((requests H.input).filter (fun q=>decide (isFork R q))).map Request.key |>.toFinset

def rowsOf (R : Finset Nat) := (range H.dates).filter (fun t=>(H.row t).key∈R)

theorem forkNames_iff {R : Finset Nat} {x : Nat} :
    x∈H.forkNames R ↔ ∃q∈requests H.input,isFork R q ∧ q.key=x := by
  simp [forkNames,and_assoc]

theorem kept_by_closed {R : Finset Nat} (closed : H.Closed R) :
    H.kept (H.forkNames R) ⊆ H.rowsOf R := by
  intro t tm
  obtain ⟨finite,positive⟩ := mem_filter.1 tm
  obtain ⟨x,xm⟩ := positive.2
  obtain ⟨fork,below⟩ := mem_filter.1 xm
  obtain ⟨q,_,issplit,key⟩ := H.forkNames_iff.1 fork
  exact mem_filter.2 ⟨finite,closed _ (H.row_mem positive.1) x (key ▸ issplit.1) below⟩

theorem rows_card {R : Finset Nat} : (H.rowsOf R).card≤H.dates :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range _)

theorem fork_dates {R : Finset Nat} : (H.forkNames R).card≤H.dates := by
  have sub : H.forkNames R⊆(range H.dates).image (fun t=>(H.row t).key) := by
    intro x xm
    obtain ⟨q,qm,_,eq⟩ := H.forkNames_iff.1 xm
    obtain ⟨t,tm,key⟩ := H.query_date (request_in qm)
    exact mem_image.2 ⟨t,mem_range.2 tm,key.trans eq⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

def visitVolume (R : Finset Nat) := H.rowCost (H.rowsOf R)

theorem retained_real {R : Finset Nat} (closed : H.Closed R) (fee : Nat×Nat→Nat) (b a p : Nat)
    (physical : (H.scene (H.forkNames R) fee).Primitive b)
    (old : (H.scene (H.forkNames R) fee).account.partners≤p)
    (expand : H.visitVolume R≤2^a*(H.dates+(H.rowsOf R).card+p+
      (H.scene (H.forkNames R) fee).account.cost)) :
    ∀j,H.visitVolume R ≤ 2^(a+1)*H.dates+2^(2*(a+BaseExponent b j+4))*
      ((H.rowsOf R).card+p+((H.forkNames R).card+1)*SplayLaminar.row j (2*(H.forkNames R).card+1)) := by
  let S := H.scene (H.forkNames R) fee
  have incl := H.kept_by_closed closed
  exact S.retained physical a _ _ p _ _ (le_refl _) (H.probes.trans (card_le_card incl))
    old (H.volume incl) expand

theorem named_real {R : Finset Nat} (closed : H.Closed R) (fee : Nat×Nat→Nat) (a b c p : Nat)
    (positive : 1≤H.dates) (physical : (H.scene (H.forkNames R) fee).Primitive b)
    (old : (H.scene (H.forkNames R) fee).account.partners≤p) (history : p≤2^c*H.dates)
    (expand : H.visitVolume R≤2^a*(H.dates+(H.rowsOf R).card+p+
      (H.scene (H.forkNames R) fee).account.cost)) :
    H.visitVolume R≤2^((2*a+4*b+c+40)*alpha0 (2*(H.forkNames R).card+1))*H.dates := by
  let S := H.scene (H.forkNames R) fee
  have incl := H.kept_by_closed closed
  exact S.named physical a c _ _ _ _ _ positive H.rows_card history H.fork_dates (le_refl _)
    (H.probes.trans (card_le_card incl)) old (H.volume incl) expand

#print axioms retained_real
#print axioms named_real
end
end SplayLaminar.Preorder.Execution
