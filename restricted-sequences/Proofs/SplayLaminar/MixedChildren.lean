import SplayLaminar.MixedExecution
import SplayLaminar.MixedBarrier
import SplayTraversal.MixedLedgerDefs

/-! Actual input daughters and their first source dates, with the whole opposite
child visited first whenever selected by the local orientation. -/
namespace SplayLaminar.Mixed
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe SplayLaminar.Preorder Finset Classical
noncomputable section

def side (d : Dir) (q : Request) := match d with | .L => q.left | .R => q.right

theorem side_whole (d : Dir) (q : Request) : WholeSubtree (side d q) q.tree := by
  cases d <;> solve | exact .left .root | exact .right .root

theorem side_excludes (d : Dir) (q : Request) (b:q.tree.IsBST) : q.key∉side d q := by
  cases d
  · exact fun h=>(lt_irrefl _) (lt_of_IsBST_left _ _ _ b h)
  · exact fun h=>(lt_irrefl _) (gt_of_IsBST_right _ _ _ b h)

namespace Execution
variable (H : Execution)
theorem request_date {q:Request} (qm:q∈Preorder.requests H.input) :
    ∃i,i<H.dates ∧ H.row i=q := by
  obtain ⟨i,v,e⟩:=H.query_date (request_in qm)
  exact ⟨i,v,H.toExecution.request_unique (H.row_mem v) qm e⟩

theorem row_order (i:Fin H.dates) : (H.row i).tree.IsBST :=
  subtree_bst H.inputBST (request_branch (H.row_mem i.isLt))

theorem in_between {U:BinaryTree Nat} (sub:WholeSubtree U H.input) {i k j:Fin H.dates}
    (left:H.word i∈U) (right:H.word j∈U) (ik:i≤k) (kj:k≤j) : H.word k∈U := by
  obtain ⟨a,b,_,window⟩:=H.subtree_window sub
  have l:=during_mem.1 ((window i).2 left)
  have r:=during_mem.1 ((window j).2 right)
  exact (window k).1 (during_mem.2 ⟨l.1.trans ik,lt_of_le_of_lt kj r.2⟩)

def child (d:Dir) (i:Fin H.dates) : Option (Fin H.dates) :=
  if h:∃j:Fin H.dates,(H.row j).tree=side d (H.row i) then some h.choose else none

theorem child_iff {d:Dir} {i j:Fin H.dates} :
    H.child d i=some j ↔ (H.row j).tree=side d (H.row i) := by
  unfold child
  split
  · rename_i h
    constructor
    · rintro e; exact Option.some.inj e ▸ h.choose_spec
    · intro e; congr 1
      exact H.word_injective (BinaryTree.node.inj (h.choose_spec.trans e.symm)).1
  · rename_i h
    constructor
    · intro impossible; cases impossible
    · intro e; exact (h ⟨j,e⟩).elim

theorem child_none {d:Dir} {i:Fin H.dates} : H.child d i=none ↔ side d (H.row i)=.nil := by
  constructor
  · intro none
    cases s:side d (H.row i) with
    | nil => rfl
    | node y l r =>
      have sub:=trans_whole (side_whole d (H.row i)) (request_branch (H.row_mem i.isLt))
      rw [s] at sub
      have qm : (⟨y,l,r⟩ : Request) ∈ Preorder.requests H.input := by
        obtain ⟨L,R,eq⟩:=Mixed.subtree_slice H.rightFirst sub
        apply (same_requests _ _).mem_iff.mp
        rw [eq]; exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
      obtain ⟨j,jm,r⟩:=H.request_date qm
      have ex:(H.row j).tree=side d (H.row i):=by rw [r,s];rfl
      have bad: H.child d i = some (⟨j,jm⟩ : Fin H.dates):=H.child_iff.mpr ex
      rw [none] at bad;contradiction
  · intro void
    cases e:H.child d i with
    | none => rfl
    | some j => have h:=(H.child_iff.mp e).trans void; cases h

theorem child_later {d:Dir} {i j:Fin H.dates} (e:H.child d i=some j) : i<j := by
  have eq:=H.child_iff.mp e
  have inside:H.word j∈(H.row i).tree := (side_whole d _).key_mem (eq ▸ request_key _)
  rcases lt_trichotomy i j with earlier|same|later
  · exact earlier
  · subst j; exact (side_excludes d _ (H.row_order i) (eq ▸ request_key _)).elim
  · exact ((H.after later i.isLt).1 inside).elim

theorem right_child_first {i j:Fin H.dates} (e:H.child .R i=some j) :
    i<j ∧ H.word i<H.word j ∧ ∀k:Fin H.dates,i<k→k<j→H.word k<H.word i := by
  have eq : (H.row j).tree=(H.row i).right := H.child_iff.mp e
  have wj : H.word j∈(H.row i).right:=eq ▸ request_key _
  refine ⟨H.child_later e,gt_of_IsBST_right _ _ _ (H.row_order i) wj,?_⟩
  intro k ik kj
  have inside:=H.in_between (request_branch (H.row_mem i.isLt)) (request_key _) (Mem.right wj) ik.le kj.le
  rcases mem_node_iff.1 inside with same|l|r
  · exact (ik.ne (H.word_injective same.symm)).elim
  · exact lt_of_IsBST_left _ _ _ (H.row_order i) l
  · exact ((H.after kj j.isLt).1 (eq.symm ▸ r)).elim

theorem left_child_first {i j:Fin H.dates} (e:H.child .L i=some j) :
    i<j ∧ H.word j<H.word i ∧ ∀k:Fin H.dates,i<k→k<j→H.word i<H.word k := by
  have eq : (H.row j).tree=(H.row i).left := H.child_iff.mp e
  have wj:H.word j∈(H.row i).left:=eq ▸ request_key _
  refine ⟨H.child_later e,lt_of_IsBST_left _ _ _ (H.row_order i) wj,?_⟩
  intro k ik kj
  have inside:=H.in_between (request_branch (H.row_mem i.isLt)) (request_key _) (Mem.left wj) ik.le kj.le
  rcases mem_node_iff.1 inside with same|l|r
  · exact (ik.ne (H.word_injective same.symm)).elim
  · exact ((H.after kj j.isLt).1 (eq.symm ▸ l)).elim
  · exact gt_of_IsBST_right _ _ _ (H.row_order i) r

end Execution
end
end SplayLaminar.Mixed
#print axioms SplayLaminar.Mixed.Execution.right_child_first
