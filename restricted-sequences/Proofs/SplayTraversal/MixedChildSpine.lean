import SplayTraversal.SpinePrefix
import SplayTraversal.DateFirm

/-! A nonlosing frame is on the inner contour of the appropriate new root
daughter. Any surviving literal daughter is entered through its root, so
the same contour above a rank cutoff is a contiguous later path segment. -/
namespace SplayTraversal.Physical.Mixed
open BinaryTree SplayTree SplayOrdinary

theorem contour_keys (d : Dir) (T : BinaryTree Nat) : ∀k∈nearContour d T,k∈T := by
  induction T with
  | nil => simp [nearContour]
  | node x l r il ir =>
    cases d <;> intro k m <;> rcases List.mem_cons.1 m with rfl|m
    · exact .here
    · exact .left (il _ m)
    · exact .here
    · exact .right (ir _ m)

theorem left_decreasing (T : BinaryTree Nat) (bst : T.IsBST) : (nearContour .L T).Pairwise (·>·) := by
  induction T with
  | nil => exact .nil
  | node k l r il _ =>
    exact List.pairwise_cons.mpr ⟨fun _ m=>lt_of_IsBST_left _ _ _ bst (contour_keys .L l _ m),
      il (IsBST_left_of_IsBST bst)⟩

theorem filter_prefix (xs : List Nat) (p : Nat→Bool)
    (init : xs.Pairwise (fun a b=>p b=true→p a=true)) : xs.filter p <+: xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨hd,tl⟩:=List.pairwise_cons.mp init
    by_cases first : p x=true
    · obtain ⟨rest,eq⟩:=ih tl
      exact ⟨rest,by simpa [first] using congrArg (List.cons x) eq⟩
    · have none : xs.filter p=[]:=List.filter_eq_nil_iff.mpr (by
        intro y ym
        simpa using mt (hd y ym) first)
      exact ⟨x::xs,by simp [first,none]⟩

theorem above_prefix_visit (T : BinaryTree Nat) (v : Nat) (ks : List Nat)
    (pre : ks <+: nearContour .L T) (high : ∀z∈ks,v<z) : ks <+: visited T v := by
  induction ks generalizing T with
  | nil => exact List.nil_prefix
  | cons k ks ih =>
    rcases pre with ⟨tail,eq⟩
    cases T with
    | nil => simp [nearContour] at eq
    | node x l r =>
      change k::(ks++tail)=x::nearContour .L l at eq
      obtain ⟨rfl,rest⟩:=List.cons.inj eq
      have lt:=high k List.mem_cons_self
      obtain ⟨endKeys,done⟩:=ih l ⟨tail,rest⟩ (fun z zm=>high _ (List.mem_cons_of_mem _ zm))
      exact ⟨endKeys,by simp [visited,lt.ne,lt,done]⟩

theorem subtree_visit_suffix {b T : BinaryTree Nat} (v : Nat) (bst : T.IsBST)
    (sub : WholeSubtree b T) (has : v∈b) : visited b v <:+ visited T v := by
  induction sub with
  | root => exact List.suffix_refl _
  | @left k l r small ih =>
    have low:=lt_of_IsBST_left _ _ _ bst (small.key_mem has)
    obtain ⟨lead,eq⟩:=ih (IsBST_left_of_IsBST bst)
    exact ⟨k::lead,by simp [visited,low.ne,low,eq]⟩
  | @right k l r small ih =>
    have high:=gt_of_IsBST_right _ _ _ bst (small.key_mem has)
    obtain ⟨lead,eq⟩:=ih (IsBST_right_of_IsBST bst)
    exact ⟨k::lead,by simp [visited,high.ne',not_lt.mpr high.le,eq]⟩

private theorem group_or_loss (fs : List (Frame Nat)) {y : Nat} (h : y∈fs.map Frame.key) :
    y∈Date.losses fs ∨ y∈(groups .L fs).map Group.winner ∨ y∈(groups .R fs).map Group.winner := by
  induction fs using List.twoStepInduction with
  | nil => simp at h
  | singleton f =>
    rcases f with ⟨d,a,s⟩
    cases d <;> simpa [groups,markSingle,Date.losses,Group.winner] using h
  | cons_cons f g fs ih =>
    rcases f with ⟨d,a,u⟩
    rcases g with ⟨e,b,v⟩
    simp only [List.map_cons,List.mem_cons] at h
    rcases h with rfl|rfl|more
    · cases d <;> cases e <;> simp [groups,markPair,markSingle,Date.losses,Group.winner]
    · cases d <;> cases e <;> simp [groups,markPair,markSingle,Date.losses,Group.winner]
    · rcases ih more with dead|high|low
      · left
        change y∈(if d=e then b::Date.losses fs else Date.losses fs)
        split <;> simp [dead]
      · right;left;rw [groups,List.map_append]; exact List.mem_append_right _ high
      · right;right;rw [groups,List.map_append]; exact List.mem_append_right _ low

theorem won_contour {T : BinaryTree Nat} {u y : Nat} (bst : T.IsBST) (has : u∈T)
    {l r} (shape : splay T u=.node u l r) (seen : y∈visited T u) (different : y≠u)
    (won : y∉Date.losses (descend T u).2) :
    y∈nearContour .R l ∨ y∈nearContour .L r := by
  obtain ⟨a,b,_,physical⟩:=ordinary_groups T u bst has
  rw [shape] at physical
  obtain ⟨_,rfl,rfl⟩:=BinaryTree.node.inj physical
  rw [visited_native bst has] at seen
  have frame : y∈(descend T u).2.map Frame.key := by
    rcases List.mem_append.1 seen with frame|last
    · exact List.mem_reverse.1 frame
    · exact (different (List.mem_singleton.1 last)).elim
  rcases (group_or_loss _ frame).resolve_left won with high|low
  · right; unfold assemble; rw [contour_fold]; exact List.mem_append_left _ (List.mem_reverse.2 high)
  · left; unfold assemble; rw [contour_fold]; exact List.mem_append_left _ (List.mem_reverse.2 low)

#print axioms won_contour
end SplayTraversal.Physical.Mixed
