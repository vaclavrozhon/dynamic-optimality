import Geometry.ConstructTrace

/-! Start at a concrete, labeled binary search tree. Its geometric
boundary consists of vertical stacks with tops equal to a common
offset minus the depth. The top profile canonically rebuilds the input
tree, and the prescribed keyed updates have one well-defined future. -/

namespace DequeGeometry
open DequeHeights

inductive SearchTree where
  | empty
  | node (left : SearchTree) (key : Int) (right : SearchTree)
  deriving Repr

namespace SearchTree

def inorder : SearchTree → List Int
  | .empty => []
  | .node l k r => l.inorder ++ k :: r.inorder

def height : SearchTree → Nat
  | .empty => 0
  | .node l _ r => max l.height r.height+1

/-- Depth of an existing key; the value on a missing key is immaterial. -/
def depth : SearchTree → Int → Nat
  | .empty, _ => 0
  | .node l k r, x => if x=k then 0 else if x<k then l.depth x+1 else r.depth x+1

def Ordered (t : SearchTree) := t.inorder.Pairwise (· < ·)

private theorem children {l r : SearchTree} {k : Int} (order : (node l k r).Ordered) :
    l.Ordered ∧ r.Ordered ∧ (∀x∈l.inorder,x<k) ∧ (∀x∈r.inorder,k<x) := by
  obtain ⟨left,rest,across⟩ := List.pairwise_append.mp order
  obtain ⟨greater,right⟩ := List.pairwise_cons.mp rest
  exact ⟨left,right,fun x hx => across x hx k (by simp),greater⟩

theorem depth_lt (t : SearchTree) (order : t.Ordered) :
    ∀x∈t.inorder, t.depth x<t.height := by
  induction t with
  | empty => simp [inorder]
  | node l k r il ir =>
    obtain ⟨ol,orr,left,right⟩ := children order
    intro x mem
    rcases List.mem_append.mp mem with lh|rh
    · have le := left x lh
      have lower := il ol x lh
      simp [depth,height,Int.ne_of_lt le,le]
      omega
    · rcases List.mem_cons.mp rh with rfl|rh
      · simp [depth,height]
      · have more := right x rh
        have lower := ir orr x rh
        simp [depth,height,Int.ne_of_gt more,Int.not_lt.mpr (Int.le_of_lt more)]
        omega

/-- Embed an ordinary binary tree in the geometric Cartesian geometry,
with the root at height h and each child exactly one unit lower. -/
def cartesian : SearchTree → Int → DequeHeights.Tree
  | .empty, _ => .gap
  | .node l _ r, h => .branch h (l.cartesian (h-1)) (r.cartesian (h-1)) .nil

private theorem cartesian_top (t : SearchTree) (h : Int) :
    ∀ x∈keys (t.cartesian h), x≤h := by
  induction t generalizing h with
  | empty => simp [cartesian,keys]
  | node l k r il ir =>
    intro x hx
    simp only [cartesian,keys,suffix,List.append_nil,List.mem_append,List.mem_cons] at hx
    rcases hx with hl|rfl|hr
    · have := il (h-1) x hl; omega
    · exact Int.le_refl _
    · have := ir (h-1) x hr; omega

theorem cartesian_valid (t : SearchTree) (h : Int) : Valid (t.cartesian h) := by
  induction t generalizing h with
  | empty => trivial
  | node l k r il ir =>
    exact ⟨il _,ir _,trivial,fun x hx => by have := cartesian_top l (h-1) x hx; omega,
      fun x hx => by have := cartesian_top r (h-1) x hx; omega,trivial⟩

theorem cartesian_keys (t : SearchTree) (order : t.Ordered) (h : Int) :
    keys (t.cartesian h) = t.inorder.map (fun x=>h-(t.depth x : Int)) := by
  induction t generalizing h with
  | empty => rfl
  | node l k r il ir =>
    obtain ⟨ol,orr,left,right⟩ := children order
    simp only [cartesian,keys,suffix,List.append_nil,inorder,List.map_append,List.map_cons,
      il ol,ir orr]
    have lm : (l.inorder.map (fun x => h-1-(l.depth x : Int))) =
        l.inorder.map (fun x => h-((node l k r).depth x : Int)) := by
      apply List.map_congr_left
      intro x inside
      have less := left x inside
      simp [depth,Int.ne_of_lt less,less]
      omega
    have rm : (r.inorder.map (fun x => h-1-(r.depth x : Int))) =
        r.inorder.map (fun x => h-((node l k r).depth x : Int)) := by
      apply List.map_congr_left
      intro x inside
      have more := right x inside
      simp [depth,Int.ne_of_gt more,Int.not_lt.mpr (Int.le_of_lt more)]
      omega
    rw [lm,rm]
    simp [depth]

/-- A finite static tree boundary. All columns are filled from zero to
their top, with the root having exactly height-many points. -/
def initialHistory (t : SearchTree) : History where
  before _ x := x∈t.inorder
  mark x s := x∈t.inorder ∧ s<t.height-t.depth x
  row _ := .idle (fun _ => Iff.rfl)
  mark_valid _ _ point := Or.inl point.1
  birth_marked _ _ neg pos := False.elim (neg pos)

theorem initial_dictionary (t : SearchTree) (order : t.Ordered) :
    Dictionary t.initialHistory t.height t.inorder := ⟨fun _ => Iff.rfl,order⟩

/-- Any two initial points in different rows and columns have a third
point at the lower row on the column of the higher one. -/
theorem initial_corner (t : SearchTree) {x : Int} {a b : Nat} (lt : a<b)
    (upper : t.initialHistory.mark x b) : t.initialHistory.mark x a :=
  ⟨upper.1,Nat.lt_trans lt upper.2⟩

private theorem latest_stack (t : SearchTree) (x : Int) (live : x∈t.inorder) (s : Nat) :
    latest t.initialHistory s x=min s (t.height-t.depth x) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [latest_succ,ih]
    by_cases more : s<t.height-t.depth x
    · have hit : t.initialHistory.mark x s := ⟨live,more⟩
      simp [hit,Nat.min_eq_left (show s+1≤t.height-t.depth x by omega)]
    · have miss : ¬t.initialHistory.mark x s := fun m => more m.2
      simp [miss,Nat.min_eq_right (show t.height-t.depth x≤s by omega),
        Nat.min_eq_right (show t.height-t.depth x≤s+1 by omega)]

theorem initial_top (t : SearchTree) (order : t.Ordered) (x : Int) (hx : x∈t.inorder) :
    value t.initialHistory t.height x=(t.height : Int)-(t.depth x : Int) := by
  have d := depth_lt t order x hx
  simp [value,latest_stack t x hx,Nat.min_eq_right (show t.height-t.depth x≤t.height by omega)]
  omega

/-- The geometric initializer has the exact prescribed unlabeled tree
shape, with the inorder keys still carrying their original values. -/
theorem initial_cartesian (t : SearchTree) (order : t.Ordered) :
    build (t.inorder.map (value t.initialHistory t.height)) = t.cartesian t.height := by
  have profile : t.inorder.map (value t.initialHistory t.height) = keys (t.cartesian t.height) := by
    rw [cartesian_keys t order]
    exact List.map_congr_left (fun x hx => initial_top t order x hx)
  rw [profile,build_keys _ (cartesian_valid ..)]

/-- With only a genuine starting binary search tree and a legal keyed
word supplied, construct a geometric Greedy execution, prove exact
initial shape and chronological mark semantics, and count its points. -/
theorem linear_deque_from_tree (q : Bool) (t : SearchTree) (order : t.Ordered)
    {w : List (Operation × Int)} (legal : LegalKeys t.inorder w) :
    ∃ G : History, ∃ points : List (Nat × Int),
      SamePast t.height t.initialHistory G ∧ KeyExecution q G t.height t.inorder w ∧
      build (t.inorder.map (value G t.height))=t.cartesian t.height ∧
      points.Nodup ∧ points.length ≤ dequeCoefficient*(t.inorder.length+w.length) ∧
      ∀j z,(j,z)∈points ↔ t.height≤j ∧ j<t.height+w.length ∧ G.mark z j := by
  obtain ⟨G,pts,past,exec,nd,fee,marks⟩ :=
    realize_points q legal t.initialHistory t.height (initial_dictionary t order)
  have profile : value G t.height = value t.initialHistory t.height := funext (fun x=>
    congrArg (fun n : Nat => (n : Int)) (past.latest_eq x).symm)
  exact ⟨G,pts,past,exec,by rw [profile,initial_cartesian t order],nd,fee,marks⟩

end SearchTree
end DequeGeometry
