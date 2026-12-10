import Splay.PathBlockLower
import SplayLaminar.FreshCost
import SplayTraversal.Retirement

/-! Protection of the open lower shore while larger requests are served. -/
namespace SplayTraversal.Physical.Record
open SplayTree BinaryTree SplayOrdinary SplayLaminar.Preorder DequeSplay.StaticPath.Blocks

structure LowerTail (m:Nat) (T B:BinaryTree Nat) : Prop where
  whole : WholeSubtree B T
  names : ∀y ∈ T,y < m ↔ y ∈ B

theorem fresh_lower_tail (T:BinaryTree Nat) (bst:T.IsBST) {x:Nat} (present:x ∈ T) :
    LowerTail x (splay T x) (leftSide (splay T x)) := by
  obtain ⟨l,r,eq⟩:=splay_root_of_contains' T x bst present
  have b:=IsBST_splay T x bst
  rw [eq] at b ⊢
  refine ⟨.left .root,?_⟩
  intro y mem
  refine ⟨fun gt=>?_,lt_of_IsBST_left _ _ _ b⟩
  rcases mem_node_iff.mp mem with eq|inL|inR
  · omega
  · exact inL
  · have := gt_of_IsBST_right _ _ _ b inR;omega

theorem LowerTail.untouched {T B:BinaryTree Nat} {m x:Nat} (e:LowerTail m T B)
    (bst:T.IsBST) (present:x ∈ T) (inside:m ≤ x) : LowerTail m (splay T x) B := by
  have miss:x∉B:=fun h=>inside.not_gt ((e.names x present).2 h)
  exact ⟨ordinary_frozen bst present e.whole miss,fun y ym=>e.names _ ((key_splay ..).1 ym)⟩

private theorem factorLow {m:Nat} {B T:BinaryTree Nat} (sub:WholeSubtree B T) (bst:T.IsBST)
    (outside:∀y ∈ T,y < m ↔ y ∈ B) (nonempty:∃y,y ∈ B) :
    ∃A:BinaryTree Nat,T=firstGap A B ∧ ∀z ∈ A,m ≤ z := by
  induction sub with
  | root => exact ⟨.nil,rfl,fun z mem=>(not_mem_nil z mem).elim⟩
  | @right k l r sub ih =>
    obtain ⟨z,zm⟩:=nonempty
    have big:=gt_of_IsBST_right _ _ _ bst (sub.key_mem zm)
    have small: z < m:=(outside _ (.right (sub.key_mem zm))).2 zm
    have conflict:=sub.key_mem ((outside k .here).1 (big.trans small))
    exact ((lt_irrefl k) (gt_of_IsBST_right _ _ _ bst conflict)).elim
  | @left k l r sub ih =>
    obtain ⟨A,eq,cap⟩:=ih (IsBST_left_of_IsBST bst) (fun y yl=>outside y (.left yl))
    have km:m ≤ k:=by
      by_contra! bad
      exact (lt_irrefl _) (lt_of_IsBST_left _ _ _ bst (sub.key_mem ((outside k .here).1 bad)))
    refine ⟨.node k A r,by rw [eq];rfl,?_⟩
    intro z mem
    rcases mem_node_iff.1 mem with h|lft|rgt
    · omega
    · exact cap z lft
    · exact km.trans (gt_of_IsBST_right _ _ _ bst rgt).le

theorem LowerTail.next_left {T B:BinaryTree Nat} {m x:Nat} (e:LowerTail m T B)
    (bst:T.IsBST) (present:x ∈ T) (record:x < m) :
    leftSide (splay T x)=leftSide (splay B x) := by
  have live: x ∈ B := (e.names _ present).1 record
  obtain ⟨A,eq,h⟩:=factorLow e.whole bst e.names ⟨x,live⟩
  rw [eq]
  exact left_side_low A B (fun y ym=>lt_of_lt_of_le record (h _ ym))
    (subtree_bst bst e.whole) live

private theorem visits_first (A B:BinaryTree Nat) (x:Nat) (upper:∀y ∈ A,x < y) :
    ∃front:List Nat, visited (firstGap A B) x=front++visited B x ∧ ∀z ∈ front,z ∈ A := by
  induction A with
  | nil => exact ⟨[],rfl,by simp⟩
  | node k l r ih _ =>
    have lt:=upper k .here
    obtain ⟨p,e,h⟩:=ih (fun y ym=>upper y (.left ym))
    refine ⟨k::p,?_,?_⟩
    · simp [firstGap,visited,lt.ne,lt,e]
    · intro z zm
      rcases List.mem_cons.1 zm with h|rest
      · exact h ▸ Mem.here
      · exact .left (h _ rest)

theorem LowerTail.full_path {T B:BinaryTree Nat} {m x:Nat} (e:LowerTail m T B)
    (bst:T.IsBST) (present:x ∈ T) (record:x < m) :
    ((visited T x).filter (fun y=>y < m))=visited B x := by
  have live: x ∈ B := (e.names _ present).1 record
  obtain ⟨A,eq,h⟩:=factorLow e.whole bst e.names ⟨x,live⟩
  obtain ⟨p,split,cap⟩:=visits_first A B x (fun y ym=>lt_of_lt_of_le record (h _ ym))
  rw [eq,split,List.filter_append]
  have lower : p.filter (fun y=>decide (y < m))=[] := List.filter_eq_nil_iff.2 (by
    intro z zm
    simp [(h z (cap z zm)).not_gt])
  have higher : (visited B x).filter (fun y=>decide (y < m))=visited B x :=
    List.filter_eq_self.2 (fun z zm=>by simpa using (e.names z (e.whole.key_mem (visited_mem zm))).2 (visited_mem zm))
  simp only [lower,higher,List.nil_append]

theorem LowerTail.no_visits {T B:BinaryTree Nat} {m x:Nat} (e:LowerTail m T B)
    (bst:T.IsBST) (present:x ∈ T) (low:m ≤ x) : (visited T x).filter (fun y=>y < m)=[] := by
  apply List.filter_eq_nil_iff.2
  intro y path
  have absent := no_hit_whole (z:=y) bst present e.whole (fun h=>low.not_gt ((e.names _ present).2 h))
  have h:¬y < m:=fun upper=>absent ((e.names _ (visited_mem path)).1 upper) path
  simp [h]

end SplayTraversal.Physical.Record
#print axioms SplayTraversal.Physical.Record.LowerTail.next_left
#print axioms SplayTraversal.Physical.Record.LowerTail.full_path
