import SplayTraversal.DateModel
import Mathlib.Tactic

namespace SplayTraversal.Physical.Date
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem on_left {k z : Nat} {l r : BinaryTree Nat} (bst : (node k l r).IsBST)
    (inT : z∈(node k l r : BinaryTree Nat)) (below : z<k) : z∈l := by
  rcases mem_node_iff.1 inT with eq|inside|right
  · omega
  · exact inside
  · have:=gt_of_IsBST_right _ _ _ bst right;omega

private theorem on_right {k z : Nat} {l r : BinaryTree Nat} (bst : (node k l r).IsBST)
    (inT : z∈(node k l r : BinaryTree Nat)) (above : k<z) : z∈r := by
  rcases mem_node_iff.1 inT with eq|left|inside
  · omega
  · have:=lt_of_IsBST_left _ _ _ bst left;omega
  · exact inside

private theorem root_seen (k x : Nat) (l r : BinaryTree Nat) :
    k∈visited (.node k l r) x := by
  by_cases eq:x=k <;> simp [visited,eq]

theorem interval_subtree {T A : BinaryTree Nat} {x y z : Nat} (sub : WholeSubtree A T)
    (bst : T.IsBST) (xm : x∈A) (ym : y∈A) (under : z∈T)
    (lower : min x y≤z) (upper : z ≤ max x y) : z∈A := by
  induction sub with
  | root=>exact under
  | @left k l r sub ih=>
    have xk:=lt_of_IsBST_left _ _ _ bst (sub.key_mem xm)
    have yk:=lt_of_IsBST_left _ _ _ bst (sub.key_mem ym)
    exact ih (IsBST_left_of_IsBST bst) (on_left bst under (by omega))
  | @right k l r sub ih=>
    have kx:=gt_of_IsBST_right _ _ _ bst (sub.key_mem xm)
    have ky:=gt_of_IsBST_right _ _ _ bst (sub.key_mem ym)
    exact ih (IsBST_right_of_IsBST bst) (on_right bst under (by omega))

theorem strict_lift {T A : BinaryTree Nat} {x y : Nat} {h : Height} (sub : WholeSubtree A T)
    (bst : T.IsBST) (xm : x∈A) (strict : Strict h A x y) : Strict h T x y := by
  refine ⟨sub.key_mem strict.1,?_⟩
  intro z zm diff lower upper
  exact strict.2 z (interval_subtree sub bst xm strict.1 zm lower upper) diff lower upper

theorem strict_seen {T : BinaryTree Nat} {h : Height} {x y : Nat} (bst : T.IsBST)
    (heap : Heap h T) (has : x∈T) (record : Strict h T x y) : y∈visited T x := by
  induction T with
  | nil=>exact (not_mem_nil _ has).elim
  | node k l r il ir=>
    rcases lt_trichotomy y k with yk|eq|ky
    · have yl:=on_left bst record.1 yk
      have xk:x<k:=by
        by_contra! bad
        have strict:=record.2 k .here yk.ne.symm (by omega) (by omega)
        have ord:=heap.1 y yl;omega
      have localRecord:Strict h l x y:=⟨yl,fun z m=>record.2 z (.left m)⟩
      have seen:=il (IsBST_left_of_IsBST bst) heap.2.2.1 (on_left bst has xk) localRecord
      simp [visited,xk,xk.ne,seen]
    · subst y;exact root_seen .. 
    · have yr:=on_right bst record.1 ky
      have kx:k<x:=by
        by_contra! bad
        have strict:=record.2 k .here ky.ne (by omega) (by omega)
        have ord:=heap.2.1 y yr;omega
      have localRecord:Strict h r x y:=⟨yr,fun z m=>record.2 z (.right m)⟩
      have seen:=ir (IsBST_right_of_IsBST bst) heap.2.2.2 (on_right bst has kx) localRecord
      simp [visited,kx.ne',not_lt_of_ge kx.le,seen]

theorem firm_strict {T : BinaryTree Nat} {h : Height} {x y : Nat} (bst : T.IsBST)
    (has : x∈T) (firm : Firm h T y) (seen : y∈visited T x) : Strict h T x y := by
  obtain ⟨l,r,sub,coldL,coldR⟩:=firm
  have inside: x∈(.node y l r : BinaryTree Nat):=(hit_root_iff bst has sub).1 seen
  apply strict_lift sub bst inside
  refine ⟨.here,?_⟩
  intro z zm ne _ _
  rcases mem_node_iff.1 zm with e|left|right
  · exact (ne e).elim
  · exact coldL z left
  · exact coldR z right

private theorem cold_of_missing {h : Height} {T : BinaryTree Nat} {x : Nat} {top : Int}
    (heap : Heap h T) (bound : ∀z∈T,h z≤top) (miss : top∉(visited T x).map h) :
    ∀z∈T,h z<top := by
  cases T with
  | nil=>intro z zm;exact (not_mem_nil _ zm).elim
  | node k l r=>
    have kr:k∈visited (.node k l r) x:=root_seen ..
    have small:h k<top:=lt_of_le_of_ne (bound k .here)
      (fun same=>miss (same ▸ List.mem_map_of_mem kr))
    intro z zm
    rcases mem_node_iff.1 zm with e|left|right
    · simpa [e] using small
    · exact (heap.1 z left).trans_lt small
    · exact (heap.2.1 z right).trans_lt small

theorem strict_of_seen_date {T : BinaryTree Nat} {h : Height} {x : Nat} {v : Int}
    (bst : T.IsBST) (heap : Heap h T) (has : x∈T) (seen : v∈(visited T x).map h) :
    ∃y, Strict h T x y ∧ h y=v := by
  induction T with
  | nil=>exact (not_mem_nil _ has).elim
  | node k l r il ir=>
    rcases lt_trichotomy x k with xk|same|kx
    · have xm:=on_left bst has xk
      by_cases lower:v∈(visited l x).map h
      · obtain ⟨y,mark,date⟩:=il (IsBST_left_of_IsBST bst) heap.2.2.1 xm lower
        exact ⟨y,strict_lift (.left .root) bst xm mark,date⟩
      · have hv:h k=v:=by simpa [visited,xk,xk.ne,lower,eq_comm] using seen
        subst v
        refine ⟨k,⟨.here,?_⟩,rfl⟩
        intro z zm diff lowerZ upperZ
        have inL:=on_left bst zm (by omega)
        exact cold_of_missing heap.2.2.1 heap.1 lower z inL
    · subst x
      have hv:h k=v:=by simpa [visited,eq_comm] using seen
      exact ⟨k,⟨.here,by intro z zm diff lo hi;simp at lo hi;omega⟩,hv⟩
    · have xm:=on_right bst has kx
      by_cases lower:v∈(visited r x).map h
      · obtain ⟨y,mark,date⟩:=ir (IsBST_right_of_IsBST bst) heap.2.2.2 xm lower
        exact ⟨y,strict_lift (.right .root) bst xm mark,date⟩
      · have hv:h k=v:=by simpa [visited,kx.ne',not_lt_of_ge kx.le,lower,eq_comm] using seen
        subst v
        refine ⟨k,⟨.here,?_⟩,rfl⟩
        intro z zm diff lowerZ upperZ
        have inR:=on_right bst zm (by omega)
        exact cold_of_missing heap.2.2.2 heap.2.1 lower z inR

def marks (h : Height) (T : BinaryTree Nat) (x : Nat) :=
  T.toKeyList.toFinset.filter (fun y=>Strict h T x y)

theorem distinct_dates_le_marks {T : BinaryTree Nat} {h : Height} {x : Nat}
    (bst : T.IsBST) (heap : Heap h T) (has : x∈T) :
    ((visited T x).map h).toFinset.card≤(marks h T x).card := by
  have covered:((visited T x).map h).toFinset⊆(marks h T x).image h:=by
    intro v vm
    obtain ⟨y,mark,date⟩:=strict_of_seen_date bst heap has (List.mem_toFinset.1 vm)
    exact mem_image.2 ⟨y,mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 mark.1),mark⟩,date⟩
  exact (card_le_card covered).trans card_image_le

end
end SplayTraversal.Physical.Date
#print axioms SplayTraversal.Physical.Date.strict_seen
#print axioms SplayTraversal.Physical.Date.firm_strict
#print axioms SplayTraversal.Physical.Date.distinct_dates_le_marks
