import SplayTraversal.FringeMarker

/-! Rank and depth witnesses on one actual search. -/
namespace SplayTraversal.Fringe
open BinaryTree SplayTree SplayTraversal.Physical
open SplayOrdinary (WholeSubtree)

def dep (T : BinaryTree Nat) (x : Nat) : Nat := (descend T x).2.length

theorem depth_in_subtree {T : BinaryTree Nat} {y q : Nat} {l r : BinaryTree Nat}
    (bst : T.IsBST) (sub : WholeSubtree (.node y l r) T)
    (mem : q∈(.node y l r : BinaryTree Nat)) (neq : q≠y) : dep T y<dep T q := by
  induction sub with
  | root =>
    rcases Nat.lt_trichotomy q y with lt|eq|gt
    · simp [dep,descend_node_eq,descend_node_lt lt]
    · contradiction
    · simp [dep,descend_node_eq,descend_node_gt gt]
  | @left k a b sub ih =>
    have yk:=lt_of_IsBST_left _ _ _ bst (sub.key_mem Mem.here)
    have qk:=lt_of_IsBST_left _ _ _ bst (sub.key_mem mem)
    simpa [dep,descend_node_lt yk,descend_node_lt qk] using ih (IsBST_left_of_IsBST bst)
  | @right k a b sub ih =>
    have ky:=gt_of_IsBST_right _ _ _ bst (sub.key_mem Mem.here)
    have kq:=gt_of_IsBST_right _ _ _ bst (sub.key_mem mem)
    simpa [dep,descend_node_gt ky,descend_node_gt kq] using ih (IsBST_right_of_IsBST bst)

theorem depth_below {T : BinaryTree Nat} {x y z : Nat} (bst : T.IsBST) (yz : y<z) (zx : z<x)
    (hy : y∈visited T x) (hz : z∈visited T x) : dep T y<dep T z := by
  induction T with
  | nil => simp [visited] at hy
  | node k l r il ir =>
    rcases Nat.lt_trichotomy x k with lt|eq|gt
    · have yk:y<k:=by omega
      have zk:z<k:=by omega
      have a:y∈visited l x:=by simpa [visited,lt.ne,lt,yk.ne] using hy
      have b:z∈visited l x:=by simpa [visited,lt.ne,lt,zk.ne] using hz
      simpa [dep,descend_node_lt yk,descend_node_lt zk] using il (IsBST_left_of_IsBST bst) a b
    · subst k
      simp [visited,zx.ne] at hz
    · have a:y=k ∨ y∈visited r x:=by simpa [visited,gt.ne',gt.not_gt] using hy
      have b:z=k ∨ z∈visited r x:=by simpa [visited,gt.ne',gt.not_gt] using hz
      rcases a with rfl|a
      · simp [dep,descend_node_eq,descend_node_gt yz]
      · have ky:=gt_of_IsBST_right _ _ _ bst (visited_mem a)
        have kz:k<z:=by omega
        have zr:=b.resolve_left kz.ne'
        simpa [dep,descend_node_gt ky,descend_node_gt kz] using ir (IsBST_right_of_IsBST bst) a zr

theorem depth_above {T : BinaryTree Nat} {x y z : Nat} (bst : T.IsBST) (xy : x<y) (yz : y<z)
    (hy : y∈visited T x) (hz : z∈visited T x) : dep T z<dep T y := by
  induction T with
  | nil => simp [visited] at hy
  | node k l r il ir =>
    rcases Nat.lt_trichotomy x k with lt|eq|gt
    · have a:y=k ∨ y∈visited l x:=by simpa [visited,lt.ne,lt] using hy
      have b:z=k ∨ z∈visited l x:=by simpa [visited,lt.ne,lt] using hz
      rcases b with rfl|b
      · simp [dep,descend_node_eq,descend_node_lt yz]
      · have zk:=lt_of_IsBST_left _ _ _ bst (visited_mem b)
        have yk:y<k:=by omega
        have yl:=a.resolve_left yk.ne
        simpa [dep,descend_node_lt yk,descend_node_lt zk] using il (IsBST_left_of_IsBST bst) yl b
    · subst k
      simp [visited,xy.ne'] at hy
    · have ky:k<y:=by omega
      have kz:k<z:=by omega
      have a:y∈visited r x:=by simpa [visited,gt.ne',gt.not_gt,ky.ne'] using hy
      have b:z∈visited r x:=by simpa [visited,gt.ne',gt.not_gt,kz.ne'] using hz
      simpa [dep,descend_node_gt ky,descend_node_gt kz] using ir (IsBST_right_of_IsBST bst) a b

theorem immediate_levels {T : BinaryTree Nat} {x a b : Nat} {p s : List Nat}
    (bst : T.IsBST) (adj : visited T x=p++a::b::s) : dep T b=dep T a+1 := by
  induction T generalizing p with
  | nil => simp [visited] at adj
  | node k l r il ir =>
    by_cases eq:x=k
    · have count:=congrArg List.length adj
      simp [visited,eq] at count
      omega
    · by_cases lt:x<k
      · simp only [visited,eq,lt,↓reduceIte] at adj
        cases p with
        | nil =>
          obtain ⟨rfl,tail⟩:=List.cons.inj adj
          cases l with
          | nil => simp [visited] at tail
          | node t A B =>
            have root : t=b := by
              by_cases e : x=t <;> simp [visited,e] at tail <;> tauto
            subst t
            have bk:=lt_of_IsBST_left _ _ _ bst (Mem.here : b∈(.node b A B : BinaryTree Nat))
            simp [dep,descend_node_lt bk,descend_node_eq]
        | cons z p =>
          obtain ⟨_,tail⟩:=List.cons.inj adj
          have aL:a∈visited l x:=by rw [tail]; simp
          have bL:b∈visited l x:=by rw [tail]; simp
          have ak:=lt_of_IsBST_left _ _ _ bst (visited_mem aL)
          have bk:=lt_of_IsBST_left _ _ _ bst (visited_mem bL)
          simpa [dep,descend_node_lt ak,descend_node_lt bk] using il (IsBST_left_of_IsBST bst) tail
      · have gt:k<x:=by omega
        simp only [visited,eq,lt,↓reduceIte] at adj
        cases p with
        | nil =>
          obtain ⟨rfl,tail⟩:=List.cons.inj adj
          cases r with
          | nil => simp [visited] at tail
          | node t A B =>
            have root : t=b := by
              by_cases e : x=t <;> simp [visited,e] at tail <;> tauto
            subst t
            have kb:=gt_of_IsBST_right _ _ _ bst (Mem.here : b∈(.node b A B : BinaryTree Nat))
            simp [dep,descend_node_gt kb,descend_node_eq]
        | cons z p =>
          obtain ⟨_,tail⟩:=List.cons.inj adj
          have aR:a∈visited r x:=by rw [tail]; simp
          have bR:b∈visited r x:=by rw [tail]; simp
          have ka:=gt_of_IsBST_right _ _ _ bst (visited_mem aR)
          have kb:=gt_of_IsBST_right _ _ _ bst (visited_mem bR)
          simpa [dep,descend_node_gt ka,descend_node_gt kb] using ir (IsBST_right_of_IsBST bst) tail

#print axioms depth_in_subtree
#print axioms immediate_levels
end SplayTraversal.Fringe
