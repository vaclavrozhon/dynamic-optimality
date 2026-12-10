module
public import SplayTraversal.Retirement

/-! The lower winners of one real splay form an uninterrupted prefix of
its left daughter's right spine. The next query to that daughter reads
the entire prefix whenever it exceeds all its keys. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary

theorem right_keys {t : BinaryTree Nat} : ∀k∈nearContour .R t,k∈t := by
  induction t with
  | nil => simp [nearContour]
  | node x l r _ ir =>
    intro k km
    rcases List.mem_cons.mp km with rfl|more
    · exact Mem.here
    · exact mem_node_iff.mpr (.inr (.inr (ir k more)))

theorem right_increasing {t : BinaryTree Nat} (bst : t.IsBST) :
    (nearContour .R t).Pairwise (· < ·) := by
  induction t with
  | nil => exact .nil
  | node x l r _ ir =>
    exact List.pairwise_cons.mpr ⟨fun _ m=>gt_of_IsBST_right _ _ _ bst (right_keys _ m),ir (IsBST_right_of_IsBST bst)⟩

private theorem smaller_prefix (c : Nat) (xs : List Nat) (sorted : xs.Pairwise (· < ·)) :
    xs.filter (· < c) <+: xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨first,tail⟩:=List.pairwise_cons.mp sorted
    by_cases low : x<c
    · obtain ⟨suffix,eq⟩:=ih tail
      exact ⟨suffix,by simp [low,eq]⟩
    · have none : xs.filter (· < c)=[] := List.filter_eq_nil_iff.mpr (by
        intro y ym; have := first y ym; simp; omega)
      exact ⟨x::xs,by simp [low,none]⟩

theorem prefix_visit {t : BinaryTree Nat} (v : Nat) (ks : List Nat)
    (right : ks <+: nearContour .R t) (low : ∀k∈ks,k<v) : ks <+: visited t v := by
  induction ks generalizing t with
  | nil => exact List.nil_prefix
  | cons k ks ih =>
    rcases right with ⟨tail,eq⟩
    cases t with
    | nil => simp [nearContour] at eq
    | node x l r =>
      change k::(ks++tail)=x::nearContour .R r at eq
      obtain ⟨rfl,rest⟩:=List.cons.inj eq
      have high:=low k List.mem_cons_self
      obtain ⟨endKeys,done⟩:=ih (t:=r) ⟨tail,rest⟩ (fun z zm=>low _ (List.mem_cons_of_mem _ zm))
      exact ⟨endKeys,by simp [visited,ne_of_gt high,not_lt_of_ge high.le,done]⟩

def spineWinners (t : BinaryTree Nat) (x c : Nat) : List Nat :=
  (lowWinners c (groups .R (descend t x).2)).reverse

theorem low_winner_root {t : BinaryTree Nat} {x c : Nat} (bst : t.IsBST) (has : x∈t) :
    ∃l r,splay t x=.node x l r ∧ spineWinners t x c <+: nearContour .R l := by
  obtain ⟨u,v,_,shape⟩:=ordinary_groups t x bst has
  let gs:=groups .R (descend t x).2
  let l:=assemble .R u (descend t x).2
  let r:=assemble .L v (descend t x).2
  change splay t x=.node x l r at shape
  have bst2:=IsBST_splay t x bst
  rw [shape] at bst2
  have ord:=right_increasing (IsBST_left_of_IsBST bst2)
  have route : nearContour .R l=(gs.map Group.winner).reverse++nearContour .R u :=
    contour_fold .R u gs
  rw [route] at ord
  obtain ⟨sorted,_,_⟩:=List.pairwise_append.mp ord
  refine ⟨l,r,shape,?_⟩
  rw [route]
  change ((gs.map Group.winner).filter (· < c)).reverse <+: _
  rw [← List.filter_reverse]
  exact List.prefix_append_of_prefix (smaller_prefix c _ sorted)

theorem winner_small {t : BinaryTree Nat} {x c z : Nat} (mem : z∈spineWinners t x c) : z<c := by
  simp only [spineWinners,lowWinners,List.mem_reverse,List.mem_filter,decide_eq_true_eq] at mem
  exact mem.2

theorem next_left_reads {t : BinaryTree Nat} {x c v : Nat} (bst : t.IsBST) (has : x∈t)
    (left : v<x) (future : c≤v) : x::spineWinners t x c <+: visited (splay t x) v := by
  obtain ⟨l,r,shape,spine⟩:=low_winner_root (c:=c) bst has
  obtain ⟨rest,eq⟩:=prefix_visit v _ spine (fun _ h=>Nat.lt_of_lt_of_le (winner_small h) future)
  exact ⟨rest,by simp [shape,visited,left,left.ne,eq]⟩

#print axioms low_winner_root
#print axioms next_left_reads
end SplayTraversal.Physical
