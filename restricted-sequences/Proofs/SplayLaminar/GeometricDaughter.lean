import SplayLaminar.GeometricIndex
import SplayLaminar.RetainedFrontier

/-! Every gap below a retained geometric piece is the full input subtree of
one actual child piece. Its genuine dictionary parent pins down the emitting
piece even when the size levels skip. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical
noncomputable section

private def parentOf (prior : Nat) : Tree → Nat → Nat
  | .nil, _ => prior
  | .node k l r, x => if x=k then prior else if x<k then parentOf k l x else parentOf k r x

private theorem root_present {G : Tree} (nonempty : G≠.nil) : rootKey G∈G := by
  cases G with
  | nil => contradiction
  | node => exact .here

private theorem whole_parent {T A : Tree} (sub : WholeSubtree A T) (bst:T.IsBST) (prior:Nat) :
    ∃p, ∀x∈A, parentOf prior T x=parentOf p A x := by
  induction sub generalizing prior with
  | root => exact ⟨prior,fun _ _=>rfl⟩
  | @left k l r s ih =>
    obtain ⟨p,yp⟩:=ih (IsBST_left_of_IsBST bst) k
    refine ⟨p,fun x xm=>?_⟩
    have low:=lt_of_IsBST_left _ _ _ bst (s.key_mem xm)
    simpa [parentOf,low,ne_of_lt low] using yp x xm
  | @right k l r s ih =>
    obtain ⟨p,yp⟩:=ih (IsBST_right_of_IsBST bst) k
    refine ⟨p,fun x xm=>?_⟩
    have high:=gt_of_IsBST_right _ _ _ bst (s.key_mem xm)
    simpa [parentOf,not_lt_of_ge high.le,ne_of_gt high] using yp x xm

private theorem gap_attachment (u:Nat) {T G:Tree} (bst:T.IsBST) (prior:Nat) (m:G∈gaps u T) :
    G=T ∨ parentOf prior T (rootKey G) ∈ sizeTop u T := by
  induction T generalizing prior with
  | nil => simp [gaps] at m
  | node k l r il ir =>
    have rootG: G≠.nil := (gap_spec u m).2.1
    rw [gaps] at m
    split at m <;> rename_i large
    · right
      simp only [sizeTop,ite_eq_left large]
      rcases List.mem_append.1 m with ml|mr
      · have low:=lt_of_IsBST_left _ _ _ bst ((gap_spec _ ml).1.key_mem (root_present rootG))
        rw [parentOf,ite_eq_right (ne_of_lt low),ite_eq_left low]
        rcases il (IsBST_left_of_IsBST bst) k ml with eq|mem
        · subst G;cases l with
          | nil=>contradiction
          | node =>simp [rootKey,parentOf]
        · exact .left mem
      · have high:=gt_of_IsBST_right _ _ _ bst ((gap_spec _ mr).1.key_mem (root_present rootG))
        rw [parentOf,ite_eq_right (ne_of_gt high),ite_eq_right (not_lt_of_ge high.le)]
        rcases ir (IsBST_right_of_IsBST bst) k mr with eq|mem
        · subst G;cases r with
          | nil=>contradiction
          | node =>simp [rootKey,parentOf]
        · exact .right mem
    · exact .inl (List.mem_singleton.1 m)

theorem parent_unique {T:Tree} (bst:T.IsBST) {q r p:Piece} (qm:q∈all T) (rm:r∈all T)
    (qp:Parent q p) (rp:Parent r p) : q=r := by
  let x:=parentOf 0 T p.name
  have attach {a:Piece} (am:a∈all T) (link:Parent a p) : x∈a.top := by
    have cert := (parts_spec _ T (all_cap _) am).1
    have g := gap_spec _ link.2.2
    have vertex: p.name∈p.ambient := root_present g.2.1
    obtain ⟨k,remap⟩:=whole_parent cert.whole bst 0
    have no : p.ambient≠a.ambient := by
      intro eq;have small:=g.2.2;rw [eq] at small;exact small.not_ge cert.lower
    have parent := (gap_attachment _ (subtree_ordered cert.whole bst) k link.2.2).resolve_left no
    rw [link.2.1];change parentOf 0 T p.name∈_
    rw [remap _ (g.1.key_mem vertex)]
    exact parent
  exact (owner_eq bst ⟨qm,attach qm qp⟩).symm.trans (owner_eq bst ⟨rm,attach rm rp⟩)

private theorem parts_entry (j:Nat) {T:Tree} (nonempty:T≠.nil) : ∃p∈parts j T,p.ambient=T := by
  induction j with
  | zero => cases T with
    | nil => contradiction
    | node => exact ⟨_,.head _,rfl⟩
  | succ j ih =>
    rw [parts]
    split
    · exact ⟨_,.head _,rfl⟩
    · exact ih

private theorem blocks_sizeTop (u:Nat) (T:Tree) :
    blocks T T (sizeTop u T)=(gaps u T).map (fun G=>(G,G)) := by
  induction T with
  | nil => rfl
  | node k l r il ir =>
    simp only [sizeTop,gaps]
    split
    · simp [blocks,il,ir]
    · rfl

private theorem blocks_full (T:Tree) : blocks T T T=[] := by
  induction T with
  | nil => rfl
  | node k l r il ir=>simp [blocks,il,ir]

private theorem parts_daughter (j:Nat) (T:Tree) (cap:T.num_nodes<threshold (j+1))
    {q:Piece} (qm:q∈parts j T) {B:Tree×Tree} (bm:B∈blocks q.ambient q.ambient q.top) :
    ∃p∈parts j T, p.ambient=B.1 ∧ Parent q p := by
  induction j generalizing T with
  | zero =>
    cases T with
    | nil => simp [parts] at qm
    | node k l r => obtain rfl:=List.mem_singleton.1 qm;simp [blocks_full] at bm
  | succ j ih =>
    rw [parts] at qm ⊢
    split at qm <;> rename_i large
    · rw [ite_eq_left large]
      rcases List.mem_cons.1 qm with rfl|deep
      · change B∈blocks T T (sizeTop (threshold (j+1)) T) at bm
        rw [blocks_sizeTop] at bm
        obtain ⟨G,gm,rfl⟩:=List.mem_map.1 bm
        have good:=gap_spec _ gm
        obtain ⟨p,pm,eq⟩:=parts_entry j good.2.1
        exact ⟨p,.tail _ (List.mem_flatMap.2 ⟨G,gm,pm⟩),eq,
          lt_of_le_of_lt (parts_spec j G good.2.2 pm).2 (Nat.lt_succ_self _),rfl,eq.symm ▸ gm⟩
      · obtain ⟨G,gm,qg⟩:=List.mem_flatMap.1 deep
        obtain ⟨p,pm,eq,link⟩:=ih G (gap_spec _ gm).2.2 qg
        exact ⟨p,.tail _ (List.mem_flatMap.2 ⟨G,gm,pm⟩),eq,link⟩
    · simpa only [ite_eq_right large] using ih T (Nat.lt_of_not_ge large) qm

theorem daughter {T:Tree} (bst:T.IsBST) {q:Piece} (qm:q∈all T) {B:Tree×Tree}
    (bm:B∈blocks q.ambient q.ambient q.top) :
    ∃p∈all T,p.ambient=B.1 ∧ prevPiece T p=q := by
  obtain ⟨p,pm,eq,link⟩:=parts_daughter _ T (all_cap _) qm bm
  have pn:p.ambient≠T:=by
    intro whole
    have g:=(gap_spec _ link.2.2).2.2
    have s:=(parts_spec _ T (all_cap _) qm).1
    have size {A B:Tree} (h:WholeSubtree A B) : A.num_nodes≤B.num_nodes:=by
      induction h with
      | root => exact le_rfl
      | left _ ih => simp only [num_nodes_node];omega
      | right _ ih => simp only [num_nodes_node];omega
    have smaller:=g.trans_le s.lower
    rw [whole] at smaller
    exact smaller.not_ge (size s.whole)
  have prior:=parent_spec pm pn
  exact ⟨p,pm,eq,parent_unique bst prior.1 qm prior.2 link⟩

end
end SplayLaminar.Preorder.Retained.Geometric
#print axioms SplayLaminar.Preorder.Retained.Geometric.daughter
