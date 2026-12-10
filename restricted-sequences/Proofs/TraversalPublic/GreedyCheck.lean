import TraversalPublic.GreedySpecification
import TraversalOrdinal.LinearFootprint

/-! Correspondence of the standalone evaluator with every genuine
geometric Greedy run having the prescribed initial search tree. -/
namespace TraversalReview
open SplayTree BinaryTree DequeGeometry DequePathSearch DequeGeometry.GreedyStatic

def initialTree : BinaryTree Int → SearchTree
  | .nil => .empty
  | .node k l r => .node (initialTree l) k (initialTree r)

private theorem tree_keys (P : BinaryTree Int) : (initialTree P).inorder = P.toKeyList := by
  induction P with
  | nil => rfl
  | node k l r il ir => simp [initialTree,SearchTree.inorder,toKeyList,il,ir]

private theorem tree_height (P : BinaryTree Int) : (initialTree P).height = Greedy.height P := by
  induction P with
  | nil => rfl
  | node k l r il ir => simp [initialTree,SearchTree.height,Greedy.height,il,ir]

private theorem tree_depth (P : BinaryTree Int) (x : Int) : (initialTree P).depth x = Greedy.depth P x := by
  induction P with
  | nil => rfl
  | node k l r il ir => simp [initialTree,SearchTree.depth,Greedy.depth,il,ir]

private theorem tree_order (P : BinaryTree Int) (bst : P.IsBST) : (initialTree P).Ordered := by
  simpa [SearchTree.Ordered,tree_keys] using (IsBST_iff_toKeyList_sorted P).mp bst

private theorem request_order (Q : BinaryTree Int) : preorder Q = SplayPath.preorder Q := by
  induction Q with
  | nil => rfl
  | node k l r il ir => simp [preorder,SplayPath.preorder,il,ir]

private theorem closed_row (ks : List Int) (h : Int → Int) (x y : Int) :
    y ∈ Greedy.row ks h x ↔ Mark (fun z => z∈ks) h x y := by
  simp only [Greedy.row,List.mem_filter,Greedy.visible,List.all_eq_true,decide_eq_true_eq,Mark]
  constructor
  · rintro ⟨yes,vis⟩
    exact ⟨yes,fun z hz span ne => by
      have := vis z hz
      unfold Between at span
      omega⟩
  · rintro ⟨yes,vis⟩
    refine ⟨yes,fun z hz => ?_⟩
    by_cases same : z=y
    · exact .inl same
    by_cases span : Between x y z
    · exact .inr (.inr (.inr (vis z hz span same)))
    · unfold Between at span
      omega

private theorem snapshot (ks : List Int) (h : Int → Int) (s : Nat) (xs : List Int) (i : Nat) :
    (Greedy.scan ks h s xs i).1 = heights (fun z => z∈ks) h s (word xs) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext z
    have cond : ((Greedy.row ks (Greedy.scan ks h s xs i).1 (word xs i)).contains z = true) ↔
        Mark (fun v => v∈ks) (heights (fun v => v∈ks) h s (word xs) i) (word xs i) z := by
      rw [List.contains_iff_mem,closed_row,ih]
    change (if (Greedy.row ks (Greedy.scan ks h s xs i).1 (word xs i)).contains z then _ else _) = _
    by_cases hot : Mark (fun v => v∈ks) (heights (fun v => v∈ks) h s (word xs) i) (word xs i) z
    · simp only [cond.mpr hot,ite_true,heights,ite_eq_left hot,Nat.cast_add,Nat.cast_one]
    · rw [ite_eq_right (cond.not.mpr hot)]
      simp only [heights,ite_eq_right hot,ih]

private theorem points_through {ks : List Int} (nd : ks.Nodup) (h : Int → Int)
    (s : Nat) (xs : List Int) (i : Nat) :
    let ps := (Greedy.scan ks h s xs i).2
    ps.Nodup ∧ ∀ j z, (j,z) ∈ ps ↔ ∃ t : Nat, t < i ∧ j = s + t ∧
      Mark (fun v=>v∈ks) (heights (fun v=>v∈ks) h s (word xs) t) (word xs t) z := by
  induction i with
  | zero => simp [Greedy.scan]
  | succ i ih =>
    obtain ⟨prior,seen⟩ := ih
    let current := Greedy.row ks (Greedy.scan ks h s xs i).1 (word xs i)
    have ranked (z : Int) : z∈current ↔ Mark (fun v=>v∈ks)
        (heights (fun v=>v∈ks) h s (word xs) i) (word xs i) z := by
      simp only [current,snapshot,closed_row]
    have row_iff (j : Nat) (z : Int) :
        (j,z)∈current.map (fun y => (s+i,y)) ↔ j=s+i ∧ z∈current := by simp [eq_comm,and_comm]
    change ((Greedy.scan ks h s xs i).2++current.map (fun y=>(s+i,y))).Nodup ∧ _
    constructor
    · apply List.nodup_append.mpr
      refine ⟨prior,?_,?_⟩
      · exact (nd.filter _).map (f:=fun y=>(s+i,y)) (fun _ _ eq => Prod.mk.inj eq |>.2)
      · rintro ⟨j,z⟩ earlier ⟨v,w⟩ later eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨t,lt,old,_⟩ := (seen _ _).mp earlier
        have := ((row_iff _ _).mp later).1
        omega
    · intro j z
      change (j,z)∈(Greedy.scan ks h s xs i).2++current.map (fun y=>(s+i,y)) ↔ _
      rw [List.mem_append,seen,row_iff,ranked]
      constructor
      · rintro (⟨t,lt,eq,hit⟩|⟨eq,hit⟩)
        · exact ⟨t,by omega,eq,hit⟩
        · exact ⟨i,by omega,eq,hit⟩
      · rintro ⟨t,lt,eq,hit⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt|rfl
        · exact .inl ⟨_,lt,eq,hit⟩
        · exact .inr ⟨eq,hit⟩

/-- Exact point set and total cost for any successful word, including repeated requests. -/
theorem greedy_agrees (P : BinaryTree Int) (bst : P.IsBST) (xs : List Int)
    (legal : ∀x∈xs,x∈P.toKeyList) {G : History} {c : Nat}
    (past : SamePast (initialTree P).height (initialTree P).initialHistory G)
    (run : HistoryRun G (initialTree P).inorder (initialTree P).height
      (xs.map (initialTree P).inorder.idxOf) c) :
    (Greedy.points P xs).length=c ∧ ∀j z, (j,z)∈Greedy.points P xs ↔
      (initialTree P).height≤j ∧ j<(initialTree P).height+xs.length ∧ G.mark z j := by
  let T:=initialTree P
  have ord:=tree_order P bst
  have domain : ∀x∈xs,x∈T.inorder := by simpa [T,tree_keys] using legal
  have pts : Greedy.points P xs =
      (Greedy.scan T.inorder (T.top T.height) T.height xs xs.length).2 := by
    have top : T.top T.height = fun y=> (Greedy.height P : Int) - Greedy.depth P y := by
      funext y
      simp [T,SearchTree.top,tree_height,tree_depth]
    rw [top]
    simp [Greedy.points,T,tree_keys,tree_height]
  obtain ⟨nd,actual⟩ := points_through (ks:=T.inorder) (ord.imp Int.ne_of_lt)
    (T.top T.height) T.height xs xs.length
  have same (j : Nat) (z : Int) : (j,z)∈Greedy.points P xs ↔
      T.height≤j ∧ j<T.height+xs.length ∧ G.mark z j := by
    rw [pts,actual]
    constructor
    · rintro ⟨t,lt,rfl,hit⟩
      exact ⟨by omega,by omega,((real_from_initial T ord xs domain past run t lt.le).2 lt z).mpr hit⟩
    · rintro ⟨lo,hi,hit⟩
      let t:=j-T.height
      have eq : j=T.height+t := by dsimp [t]; omega
      have lt : t<xs.length := by omega
      exact ⟨t,lt,eq,((real_from_initial T ord xs domain past run t lt.le).2 lt z).mp (eq ▸ hit)⟩
  obtain ⟨real,real_nd,count,mem⟩ := run.mark_cardinality
  have eq (u : Nat×Int) : u∈Greedy.points P xs ↔ u∈real := by
    obtain ⟨j,z⟩:=u
    simpa only [List.length_map] using (same j z).trans (by simpa only [List.length_map] using (mem j z).symm)
  refine ⟨?_,same⟩
  have output_nd : (Greedy.points P xs).Nodup := pts ▸ nd
  exact (Nat.le_antisymm (output_nd.length_le_of_subset (fun u=> (eq u).mp))
    (real_nd.length_le_of_subset (fun u=> (eq u).mpr))).trans count

private theorem support_agrees (P : BinaryTree Int) (xs : List Int) :
    Greedy.supportSize P xs=((initialTree P).prune xs).inorder.length := by
  induction P generalizing xs with
  | nil => rfl
  | node a l r il ir =>
    cases xs with
    | nil => simp [Greedy.supportSize,initialTree,SearchTree.prune,SearchTree.inorder]
    | cons x xs => simp [Greedy.supportSize,initialTree,SearchTree.prune,SearchTree.inorder,il,ir]; omega

private theorem partial_bounds (P Q : BinaryTree Int) (pb : P.IsBST) (qb : Q.IsBST)
    (has : ∀x,x∈Q→x∈P) :
    let k:=Greedy.supportSize P (preorder Q)
    k≤Greedy.cost P Q ∧ Greedy.cost P Q≤(19+GreedyTraversal.coefficient)*k := by
  let T:=initialTree P
  have legal : ∀x∈Q.toKeyList,x∈T.inorder := fun x hx=>by
    simpa [T,tree_keys,←mem_iff_mem_toKeyList] using has x (mem_iff_mem_toKeyList.mpr hx)
  have wordLegal : ∀x∈SplayPath.preorder Q,x∈P.toKeyList := fun x hx=> by
    simpa [T,tree_keys] using legal x ((SplayPath.preorder_perm Q).mem_iff.mp hx)
  obtain ⟨G,c,_,past,run,_⟩:=GreedyTraversal.ordinary_execution T (tree_order P pb) Q qb legal
  have same := (greedy_agrees P pb _ wordLegal past run).1
  simpa only [Greedy.cost,request_order,support_agrees,same] using
    GreedyTraversal.exact_support_cost T (tree_order P pb) Q qb legal past run

theorem greedy_sparse_traversal : SparseGreedyTraversalBound :=
  ⟨19+GreedyTraversal.coefficient,by omega,partial_bounds⟩

theorem greedy_traversal : GreedyTraversalBound := by
  refine ⟨19+GreedyTraversal.coefficient,by omega,?_⟩
  intro P Q pb qb same
  have all:=partial_bounds P Q pb qb (fun x hx=>(same x).2 hx)
  have keys : Q.toKeyList=P.toKeyList := ((IsBST_iff_toKeyList_sorted Q).mp qb).eq_of_mem_iff
    ((IsBST_iff_toKeyList_sorted P).mp pb) (fun z=>by simpa only [←mem_iff_mem_toKeyList] using (same z).symm)
  have own : ∀x∈SplayPath.preorder Q,x∈(initialTree P).inorder := by
    intro x xm
    rw [tree_keys,←keys]
    exact (SplayPath.preorder_perm Q).mem_iff.mp xm
  have subset : P.toKeyList ⊆ ((initialTree P).prune (SplayPath.preorder Q)).inorder := by
    intro x xm
    exact legal_pruned _ (tree_order P pb) _ own x ((SplayPath.preorder_perm Q).mem_iff.mpr (keys ▸ xm))
  have dim : Greedy.supportSize P (preorder Q)=P.num_nodes := by
    rw [request_order,support_agrees,num_nodes_eq_length_toKeyList]
    apply Nat.le_antisymm
    · simpa only [tree_keys] using ((initialTree P).prune_sublist (SplayPath.preorder Q)).length_le
    · exact ((IsBST_iff_toKeyList_sorted P).mp pb).nodup.length_le_of_subset subset
  simpa only [dim] using all

end TraversalReview
#print axioms TraversalReview.greedy_agrees
#print axioms TraversalReview.greedy_sparse_traversal
#print axioms TraversalReview.greedy_traversal
