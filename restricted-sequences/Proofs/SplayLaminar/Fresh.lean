module
public import SplayLaminar.Preorder
import Mathlib.Tactic

/-! Before a physical key has had its own query, every true preorder
search that visits it belongs to an ancestor in the input BST. This
statement uses the actual bottom-up splay and its exact search path. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical

structure Event where
  request : Request
  state : BinaryTree Nat
  deriving Inhabited

def Event.hits (e : Event) := visited e.state e.request.key
def trace (T : BinaryTree Nat) : List Request → List Event
  | [] => []
  | q::tail => ⟨q,T⟩ :: trace (splay T q.key) tail
def advance (T : BinaryTree Nat) : List Request → BinaryTree Nat
  | [] => T
  | q::tail => advance (splay T q.key) tail

theorem trace_append (T : BinaryTree Nat) (a b : List Request) :
    trace T (a++b)=trace T a ++ trace (advance T a) b := by
  induction a generalizing T with
  | nil => rfl
  | cons q qs ih => simp only [List.cons_append,trace,advance,ih]

theorem trace_keys (T : BinaryTree Nat) (xs : List Request) :
    (trace T xs).map Event.request=xs := by
  induction xs generalizing T with
  | nil => rfl
  | cons a as ih => simp [trace,ih]

theorem entry_in {T : BinaryTree Nat} {xs : List Request} {e : Event}
    (mem : e∈trace T xs) : e.request∈xs :=
  trace_keys T xs ▸ List.mem_map_of_mem mem

theorem key_splay (T : BinaryTree Nat) (q x : Nat) : x∈splay T q ↔ x∈T := by
  simp only [BinaryTree.mem_iff_mem_toKeyList,toKeyList_splay]

theorem key_advance (T : BinaryTree Nat) (xs : List Request) (x : Nat) : x∈advance T xs ↔ x∈T := by
  induction xs generalizing T with
  | nil => rfl
  | cons q qs ih => exact (ih (splay T q.key)).trans (key_splay T q.key x)

theorem bst_advance (T : BinaryTree Nat) (xs : List Request) (bst : T.IsBST) : (advance T xs).IsBST := by
  induction xs generalizing T with
  | nil => exact bst
  | cons q qs ih => exact ih _ (IsBST_splay T q.key bst)

theorem no_hit_whole {T B : BinaryTree Nat} {q z : Nat} (bst : T.IsBST) (has : q∈T)
    (sub : WholeSubtree B T) (outside : q∉B) (zm : z∈B) : z∉visited T q := by
  obtain ⟨l,r,under⟩ := exists_original_branch zm
  exact fun hit=>outside (under.key_mem ((hit_root_iff bst has (trans_whole under sub)).1 hit))

theorem disjoint_walk {B T : BinaryTree Nat} (bst : T.IsBST) (xs : List Request)
    (present : ∀q∈xs,q.key∈T) (outside : ∀q∈xs,q.key∉B) (sub : WholeSubtree B T) :
    ∀e∈trace T xs,∀z∈B,z∉e.hits := by
  induction xs generalizing T with
  | nil => simp [trace]
  | cons q qs ih =>
    have valid := present q List.mem_cons_self
    have miss := outside q List.mem_cons_self
    intro e mem z zm
    rcases List.mem_cons.1 mem with eq|tail
    · subst e;exact no_hit_whole bst valid sub miss zm
    · apply ih (IsBST_splay T q.key bst) (fun a am=>(key_splay _ _ _).2
        (present _ (List.mem_cons_of_mem _ am))) (fun a am=>outside _ (List.mem_cons_of_mem _ am))
        (ordinary_frozen bst valid sub miss) e tail z zm

def AncestorHit (a b : Event) : Prop := b.request.key∈a.hits → b.request.key∈a.request.tree

theorem future_hits (Q T : BinaryTree Nat) (qBST : Q.IsBST) (tBST : T.IsBST)
    (contains : ∀x∈Q,x∈T) : (trace T (requests Q)).Pairwise AncestorHit := by
  induction Q generalizing T with
  | nil => exact .nil
  | node k l r il ir =>
    let next := splay T k
    let rightStart := advance next (requests l)
    have rootHas : k∈T := contains k Mem.here
    have nextB : next.IsBST := IsBST_splay T k tBST
    have nextHas {x : Nat} (inside : x∈(.node k l r : BinaryTree Nat)) : x∈next :=
      (key_splay T k x).2 (contains x inside)
    have leftHas {x : Nat} (xl : x∈l) : x∈next := nextHas (mem_node_iff.2 (.inr (.inl xl)))
    have rightHas {x : Nat} (xr : x∈r) : x∈rightStart :=
      (key_advance next _ x).2 (nextHas (mem_node_iff.2 (.inr (.inr xr))))
    have leftSafe := il next (IsBST_left_of_IsBST qBST) nextB (fun _=>leftHas)
    have rightSafe := ir rightStart (IsBST_right_of_IsBST qBST) (bst_advance _ _ nextB) (fun _=>rightHas)
    change (⟨⟨k,l,r⟩,T⟩::trace next (requests l++requests r)).Pairwise AncestorHit
    rw [trace_append,List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,leftSafe,rightSafe,?_⟩
    · intro e em _
      rcases List.mem_append.1 em with lm|rm
      · exact mem_node_iff.2 (.inr (.inl (request_in (entry_in lm))))
      · exact mem_node_iff.2 (.inr (.inr (request_in (entry_in rm))))
    · intro a am b bm hit
      have rightKey : b.request.key∈r := request_in (entry_in bm)
      have above := gt_of_IsBST_right _ _ _ qBST rightKey
      obtain ⟨L,R,atRoot⟩ := splay_root_of_contains' T k tBST rootHas
      change next=.node k L R at atRoot
      have rightIn : b.request.key∈R := by
        have all := nextHas (mem_node_iff.2 (.inr (.inr rightKey)))
        rw [atRoot] at all
        have ordered := atRoot ▸ nextB
        rcases mem_node_iff.1 all with eq|inL|inR
        · omega
        · have := lt_of_IsBST_left _ _ _ ordered inL;omega
        · exact inR
      have unentered (q : Request) (qm : q∈requests l) : q.key∉R := by
        have less := lt_of_IsBST_left _ _ _ qBST (request_in qm)
        exact fun inR=>(lt_asymm less (gt_of_IsBST_right _ _ _ (atRoot ▸ nextB) inR))
      have whole : WholeSubtree R next := by rw [atRoot];exact .right .root
      exact False.elim (disjoint_walk nextB (requests l) (fun _ qm=>leftHas (request_in qm))
        unentered whole a am b.request.key rightIn hit)

#print axioms future_hits
end SplayLaminar.Preorder
