module
public import SplayTraversal.LowerGroups

/-! Every losing lower frame in a wholly low same-side group becomes the
root of a literal subtree below the rank cutoff. Once all remaining
queries are above that cutoff its retirement is permanent. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary

theorem whole_in_fold {α : Type} (d : Dir) (t : BinaryTree α) (gs : List (Group α)) :
    WholeSubtree t (gs.foldl (place d) t) := by
  induction gs generalizing t with
  | nil => exact .root
  | cons g gs ih =>
    have inner : WholeSubtree t (place d t g) := by cases d <;> cases g <;> solve | exact .right .root | exact .left .root
    exact nested_subtree inner (ih (place d t g))

theorem locate_group {α : Type} (d : Dir) (t : BinaryTree α) (gs : List (Group α))
    {g : Group α} (mem : g∈gs) : ∃s,WholeSubtree (place d s g) (gs.foldl (place d) t) := by
  induction gs generalizing t with
  | nil => simp at mem
  | cons h gs ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨t,whole_in_fold d _ _⟩
    · exact ih (place d t h) later

theorem subtree_bst {α : Type} [LinearOrder α] {b t : BinaryTree α}
    (bst : t.IsBST) (whole : WholeSubtree b t) : b.IsBST := by
  induction whole with
  | root => exact bst
  | left _ ih => exact ih (IsBST_left_of_IsBST bst)
  | right _ ih => exact ih (IsBST_right_of_IsBST bst)

def lowRetired (t : BinaryTree Nat) (x c : Nat) : List Nat :=
  (groups .R (descend t x).2).filterMap (lowLoser c)

theorem native_retired {z x c : Nat} {t : BinaryTree Nat} (bst : t.IsBST) (has : x∈t)
    (retired : z∈lowRetired t x c) :
    ∃l r,WholeSubtree (.node z l r) (splay t x) ∧ ∀k∈(.node z l r : BinaryTree Nat),k<c := by
  obtain ⟨rl,rr,_,shape⟩:=ordinary_groups t x bst has
  obtain ⟨g,mem,equals⟩:=List.mem_filterMap.mp retired
  cases g with
  | single => simp [lowLoser] at equals
  | paired a u b v =>
    by_cases low : a<c ∧ b<c
    · simp [lowLoser,low] at equals
      subst b
      obtain ⟨w,saved⟩:=locate_group .R rl _ mem
      have outer : WholeSubtree (.node a (.node z v u) w) (splay t x) := shape ▸ .left saved
      have bstA:=subtree_bst (IsBST_splay t x bst) outer
      have below : WholeSubtree (.node z v u) (splay t x) := nested_subtree (.left .root) outer
      exact ⟨v,u,below,fun _ h=>Nat.lt_trans (lt_of_IsBST_left _ _ _ bstA h) low.1⟩
    · simp [lowLoser,low] at equals

theorem retirement_final {m : Nat} {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST)
    (has : ∀i,w i∈t) {u j : Fin m} (old : u < j) {z c : Nat}
    (dead : z∈lowRetired (splaySeq t w u.castSucc) (w u) c)
    (later : ∀i : Fin m,u < i → c≤w i) : z∉visited (splaySeq t w j.castSucc) (w j) := by
  obtain ⟨l,r,whole,all⟩:=native_retired (seq_bst bst _ _) (seq_member (has u) _ _) dead
  rw [← splaySeq_succ] at whole
  have miss (i : Fin m) (ui : u < i) : w i∉(.node z l r : BinaryTree Nat) :=
    fun inner=>Nat.not_lt_of_ge (later i ui) (all _ inner)
  have seen:=seq_hit_root_iff w bst has u.succ j (show u.val+1 ≤ j.val from old) whole
    (fun i ui _=>miss i ui)
  exact fun h=>miss j old (seen.mp h)

#print axioms native_retired
#print axioms retirement_final
end SplayTraversal.Physical
