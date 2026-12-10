module
public import SplayLaminar.AtomPool
import Mathlib.Tactic

/-! All surviving retained names in a single gap atom occur on one true
ancestor chain. Original unretained names passively removed at its own
pivots are in the same atom as their unique owning retained vertex. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section

def Divides (v : Request) (x y : Nat) : Prop :=
  (x∈v.left ∧ y∈v.right) ∨ (y∈v.left ∧ x∈v.right)

theorem ancestors_or_split {Q : BinaryTree Nat} {a b : Request} (am : a∈requests Q) (bm : b∈requests Q) :
    b.key∈a.tree ∨ a.key∈b.tree ∨ ∃v∈requests Q,Divides v a.key b.key := by
  induction Q with
  | nil => simp [requests] at am
  | node k l r il ir =>
    rcases List.mem_cons.1 am with eq|rest
    · subst a;exact .inl (request_in bm)
    rcases List.mem_cons.1 bm with eq|rest'
    · subst b;exact .inr (.inl (request_in am))
    rcases List.mem_append.1 rest with la|ra <;> rcases List.mem_append.1 rest' with lb|rb
    · rcases il la lb with h|h|⟨v,vm,div⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ vm),div⟩)
    · exact .inr (.inr ⟨_,List.mem_cons_self,.inl ⟨request_in la,request_in rb⟩⟩)
    · exact .inr (.inr ⟨_,List.mem_cons_self,.inr ⟨request_in lb,request_in ra⟩⟩)
    · rcases ir ra rb with h|h|⟨v,vm,div⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ vm),div⟩)

namespace Execution
variable (H : Execution)
theorem request_unique {a b : Request} (am : a∈requests H.input) (bm : b∈requests H.input)
    (key : a.key=b.key) : a=b := by
  have invert (a : Request) (am : a∈requests H.input) : ∃t,t<H.dates ∧ H.row t=a := by
    rw [←trace_keys H.initial (requests H.input)] at am
    obtain ⟨e,em,eq⟩ := List.mem_map.1 am
    obtain ⟨t,tm,h⟩ := List.getElem_of_mem em
    exact ⟨t,tm,by unfold row;rw [H.at_eq tm];exact (congrArg Event.request h).trans eq⟩
  obtain ⟨s,sm,rfl⟩ := invert a am
  obtain ⟨t,tm,rfl⟩ := invert b bm
  exact congrArg H.row (H.row_injective sm tm key)

theorem marked_here {R : Finset Nat} {q : Request} (qm : q∈requests H.input) :
    q.key∈H.forkNames R ↔ isFork R q := by
  constructor
  · intro inside
    obtain ⟨b,bm,sp,key⟩ := H.forkNames_iff.1 inside
    exact H.request_unique bm qm key ▸ sp
  · exact fun split=>H.forkNames_iff.2 ⟨q,qm,split,rfl⟩

theorem atom_chain {R : Finset Nat} (closed : H.Closed R) {s t : Nat}
    (sm : s∈H.rowsOf R) (tm : t∈H.rowsOf R) (st : s<t)
    (same : color (H.forkNames R) (H.row s).key=color (H.forkNames R) (H.row t).key) :
    WholeSubtree (H.row t).tree (H.row s).tree := by
  have timeS := mem_range.1 (mem_filter.1 sm).1
  have timeT := mem_range.1 (mem_filter.1 tm).1
  have old := H.after st timeT
  rcases ancestors_or_split (H.row_mem timeS) (H.row_mem timeT) with root|forbid|⟨v,vm,div⟩
  · exact old.2 _ root (request_key _)
  · exact False.elim (old.1 forbid)
  have retained (x : Nat) (xr : x∈R) (yl : x∈v.left) : v.key∈R :=
    closed _ vm _ xr (mem_node_iff.2 (.inr (.inl yl)))
  have bst := subtree_ordered (request_branch vm) H.inputBST
  rcases div with ⟨xl,yr⟩|⟨yl,xr⟩
  · have found := (H.marked_here vm).2 ⟨retained _ (mem_filter.1 sm).2 xl,
      ⟨_,(mem_filter.1 sm).2,xl⟩,_,(mem_filter.1 tm).2,yr⟩
    have left := color_strict (lt_of_IsBST_left _ _ _ bst xl) (.inr found)
    have right := color_strict (gt_of_IsBST_right _ _ _ bst yr) (.inl found)
    exact False.elim (Nat.ne_of_lt (left.trans right) same)
  · have found := (H.marked_here vm).2 ⟨retained _ (mem_filter.1 tm).2 yl,
      ⟨_,(mem_filter.1 tm).2,yl⟩,_,(mem_filter.1 sm).2,xr⟩
    have left := color_strict (lt_of_IsBST_left _ _ _ bst yl) (.inr found)
    have right := color_strict (gt_of_IsBST_right _ _ _ bst xr) (.inl found)
    exact False.elim (Nat.ne_of_lt (left.trans right) same.symm)

theorem dropped_color {R : Finset Nat} {q : Request} {x : Nat} (qm : q∈requests H.input)
    (drop : Dropped R q x) : color (H.forkNames R) x=color (H.forkNames R) q.key := by
  have bst := subtree_ordered (request_branch qm) H.inputBST
  apply gap_constant H.inputBST qm H.true_forks (dropped_mem drop) (request_key q)
  intro d dm between
  obtain ⟨mark,inQ⟩ := mem_filter.1 dm
  have kept : d∈R := by
    obtain ⟨r,rm,sp,eq⟩ := H.forkNames_iff.1 mark
    exact eq ▸ sp.1
  have rootUnmarked : q.key∉H.forkNames R := by
    intro h
    obtain ⟨_,⟨a,ar,al⟩,b,br,bl⟩ := (H.marked_here qm).1 h
    rcases drop with ⟨_,noL⟩|⟨_,noR⟩
    · exact noL _ ar al
    · exact noR _ br bl
  rcases mem_node_iff.1 inQ with atRoot|left|right
  · exact rootUnmarked (atRoot ▸ mark)
  · rcases drop with ⟨_,noL⟩|⟨xm,_⟩
    · exact noL _ kept left
    · have lt := lt_of_IsBST_left _ _ _ bst left
      have gt := gt_of_IsBST_right _ _ _ bst xm
      have low := between.1
      simp only [min_eq_right gt.le] at low
      omega
  · rcases drop with ⟨xm,_⟩|⟨_,noR⟩
    · have gt := gt_of_IsBST_right _ _ _ bst right
      have lt := lt_of_IsBST_left _ _ _ bst xm
      have hi := between.2
      simp only [max_eq_right lt.le] at hi
      omega
    · exact noR _ kept right

#print axioms atom_chain
#print axioms dropped_color
end Execution
end
end SplayLaminar.Preorder
