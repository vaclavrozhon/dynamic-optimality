import Splay.PathBlockRecords
import SplayLaminar.FreshCost
import SplayTraversal.Retirement

/-! The part of the physical tree above the greatest previously requested key
is frozen until the next record. At a new record the upper subtree depends
only on that previously frozen part. -/
namespace SplayTraversal.Physical.Record
open SplayTree BinaryTree SplayOrdinary SplayLaminar.Preorder DequeSplay.StaticPath.Blocks

structure UpperTail (m:Nat) (T B:BinaryTree Nat) : Prop where
  whole : WholeSubtree B T
  names : ∀y ∈ T,m < y ↔ y ∈ B

theorem fresh_tail (T:BinaryTree Nat) (bst:T.IsBST) {x:Nat} (present:x ∈ T) :
    UpperTail x (splay T x) (rightSide (splay T x)) := by
  obtain ⟨l,r,eq⟩:=splay_root_of_contains' T x bst present
  have b:=IsBST_splay T x bst
  rw [eq] at b ⊢
  refine ⟨.right .root,?_⟩
  intro y mem
  refine ⟨fun gt=>?_,gt_of_IsBST_right _ _ _ b⟩
  rcases mem_node_iff.mp mem with eq|inL|inR
  · omega
  · have := lt_of_IsBST_left _ _ _ b inL;omega
  · exact inR

theorem UpperTail.untouched {T B:BinaryTree Nat} {m x:Nat} (e:UpperTail m T B)
    (bst:T.IsBST) (present:x ∈ T) (inside:x ≤ m) : UpperTail m (splay T x) B := by
  have miss:x∉B:=fun h=>inside.not_gt ((e.names x present).2 h)
  exact ⟨ordinary_frozen bst present e.whole miss,fun y ym=>e.names _ ((key_splay ..).1 ym)⟩

private theorem factor {m:Nat} {B T:BinaryTree Nat} (sub:WholeSubtree B T) (bst:T.IsBST)
    (outside:∀y ∈ T,m < y ↔ y ∈ B) (nonempty:∃y,y ∈ B) :
    ∃A:BinaryTree Nat,T=lastGap A B ∧ ∀z ∈ A,z ≤ m := by
  induction sub with
  | root => exact ⟨.nil,rfl,fun z mem=>(not_mem_nil z mem).elim⟩
  | @left k l r sub ih =>
    obtain ⟨z,zm⟩:=nonempty
    have small:=lt_of_IsBST_left _ _ _ bst (sub.key_mem zm)
    have large: m < z:=(outside _ (.left (sub.key_mem zm))).2 zm
    have conflict:=sub.key_mem ((outside k .here).1 (large.trans small))
    exact ((lt_irrefl k) (lt_of_IsBST_left _ _ _ bst conflict)).elim
  | @right k l r sub ih =>
    obtain ⟨A,eq,cap⟩:=ih (IsBST_right_of_IsBST bst) (fun y yr=>outside y (.right yr))
    have km:k ≤ m:=by
      by_contra! bad
      exact (lt_irrefl _) (gt_of_IsBST_right _ _ _ bst (sub.key_mem ((outside k .here).1 bad)))
    refine ⟨.node k l A,by rw [eq];rfl,?_⟩
    intro z mem
    rcases mem_node_iff.1 mem with h|lft|rgt
    · omega
    · exact (lt_of_IsBST_left _ _ _ bst lft).le.trans km
    · exact cap z rgt

theorem UpperTail.next_right {T B:BinaryTree Nat} {m x:Nat} (e:UpperTail m T B)
    (bst:T.IsBST) (present:x ∈ T) (record:m < x) :
    rightSide (splay T x)=rightSide (splay B x) := by
  have live: x ∈ B := (e.names _ present).1 record
  obtain ⟨A,eq,h⟩:=factor e.whole bst e.names ⟨x,live⟩
  rw [eq]
  exact right_side_high A B (fun y ym=>lt_of_le_of_lt (h _ ym) record)
    (subtree_bst bst e.whole) live

private theorem visits_last (A B:BinaryTree Nat) (x:Nat) (upper:∀y ∈ A,y < x) :
    ∃front:List Nat, visited (lastGap A B) x=front++visited B x ∧ ∀z ∈ front,z ∈ A := by
  induction A with
  | nil => exact ⟨[],rfl,by simp⟩
  | node k l r _ ih =>
    have lt:=upper k .here
    obtain ⟨p,e,h⟩:=ih (fun y ym=>upper y (.right ym))
    refine ⟨k::p,?_,?_⟩
    · simp [lastGap,visited,lt.ne',lt.not_gt,e]
    · intro z zm
      rcases List.mem_cons.1 zm with h|rest
      · exact h ▸ Mem.here
      · exact .right (h _ rest)

theorem UpperTail.full_path {T B:BinaryTree Nat} {m x:Nat} (e:UpperTail m T B)
    (bst:T.IsBST) (present:x ∈ T) (record:m < x) :
    ((visited T x).filter (fun y=>m < y))=visited B x := by
  have live: x ∈ B := (e.names _ present).1 record
  obtain ⟨A,eq,h⟩:=factor e.whole bst e.names ⟨x,live⟩
  obtain ⟨p,split,cap⟩:=visits_last A B x (fun y ym=>lt_of_le_of_lt (h _ ym) record)
  rw [eq,split,List.filter_append]
  have lower : p.filter (fun y=>decide (m < y))=[] := List.filter_eq_nil_iff.2 (by
    intro z zm
    simp [(h z (cap z zm)).not_gt])
  have higher : (visited B x).filter (fun y=>decide (m < y))=visited B x :=
    List.filter_eq_self.2 (fun z zm=>by simpa using (e.names z (e.whole.key_mem (visited_mem zm))).2 (visited_mem zm))
  simp only [lower,higher,List.nil_append]

theorem UpperTail.no_visits {T B:BinaryTree Nat} {m x:Nat} (e:UpperTail m T B)
    (bst:T.IsBST) (present:x ∈ T) (low:x ≤ m) : (visited T x).filter (fun y=>m < y)=[] := by
  apply List.filter_eq_nil_iff.2
  intro y path
  have absent := no_hit_whole (z:=y) bst present e.whole (fun h=>low.not_gt ((e.names _ present).2 h))
  have h:¬m < y:=fun upper=>absent ((e.names _ (visited_mem path)).1 upper) path
  simp [h]

end SplayTraversal.Physical.Record
#print axioms SplayTraversal.Physical.Record.UpperTail.next_right
#print axioms SplayTraversal.Physical.Record.UpperTail.full_path
