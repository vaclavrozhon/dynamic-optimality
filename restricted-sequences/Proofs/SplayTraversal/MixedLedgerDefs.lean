import SplayTraversal.LossBracket
import SplayTraversal.HistoricalRows

/-! Literal visits, losses and winners for a successful bottom-up Splay execution.
The interval endpoints belong to the input subtree of the current request. -/
namespace SplayTraversal.Physical.Mixed
open SplayTree BinaryTree Finset
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev state {n : Nat} (t : BinaryTree Nat) (w : Fin n → Nat) (i : Fin n) :=
  splaySeq t w i.castSucc

abbrev path {n : Nat} (t : BinaryTree Nat) (w : Fin n → Nat) (i : Fin n) :=
  visited (state t w i) (w i)

abbrev loss {n : Nat} (t : BinaryTree Nat) (w : Fin n → Nat) (i : Fin n) :=
  Date.losses (descend (state t w i) (w i)).2

def outside (d : Dir) (l h y : Nat) : Prop :=
  match d with
  | .L => y < l
  | .R => h < y

def winners {n : Nat} (t : BinaryTree Nat) (w : Fin n → Nat) (i : Fin n)
    (d : Dir) (l h : Nat) : Finset Nat :=
  (path t w i).toFinset.filter fun y => outside d l h y ∧ y ∉ loss t w i

def exteriorLoss {n : Nat} (t : BinaryTree Nat) (w : Fin n → Nat) (i : Fin n)
    (l h : Nat) : Finset Nat :=
  (loss t w i).toFinset.filter fun y => y < l ∨ h < y

def terminal {n : Nat} (t : BinaryTree Nat) (w : Fin n → Nat) (i : Fin n) : Finset Nat :=
  (path t w i).toFinset.filter fun y => ∀j : Fin n, i < j → y ∉ path t w j

def names {n : Nat} (t : BinaryTree Nat) (w : Fin n → Nat) : Finset Nat :=
  univ.biUnion fun i : Fin n => (path t w i).toFinset

structure Calendar {n : Nat} (t : BinaryTree Nat) (w : Fin n → Nat) where
  lo : Fin n → Nat
  hi : Fin n → Nat
  low_request : ∀i, ∃j, w j = lo i
  high_request : ∀i, ∃j, w j = hi i
  bounds : ∀i, lo i ≤ w i ∧ w i ≤ hi i
  separatesLow : ∀i j, i < j → w j < lo i → ∀y ∈ path t w i, w j < y
  separatesHigh : ∀i j, i < j → hi i < w j → ∀y ∈ path t w i, y < w j
  child : Dir → Fin n → Option (Fin n)
  unique_child : ∀d i e j k, child d i = some k → child e j = some k → d = e ∧ i = j
  left_present : ∀i j, child .L i = some j → i < j ∧ lo i ≤ w j ∧ w j < w i ∧
    (∀k, i < k → k < j → w i < w k) ∧ lo i ≤ lo j ∧ hi j ≤ hi i
  right_present : ∀i j, child .R i = some j → i < j ∧ w i < w j ∧ w j ≤ hi i ∧
    (∀k, i < k → k < j → w k < w i) ∧ lo i ≤ lo j ∧ hi j ≤ hi i
  left_absent : ∀i, child .L i = none → ∀j, i < j → w j < w i → w j < lo i
  right_absent : ∀i, child .R i = none → ∀j, i < j → w i < w j → hi i < w j

end
end SplayTraversal.Physical.Mixed
