import SplayLaminar.GeometricCost
import SplayLaminar.RetainedPreferred

/-! The genuine rank at the top of a geometric piece identifies it uniquely.
Every input rank has one owning piece. Except at the root the parent is a
piece whose literal top cut exposes the child's entire ambient subtree. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical
noncomputable section

def rootKey : Tree→Nat | .nil=>0 | .node k _ _=>k

def Piece.name (p:Piece) := rootKey p.ambient

instance : Inhabited Piece := ⟨⟨.nil,.nil,0⟩⟩

private theorem flag_mass (T:Tree) (bst:T.IsBST) (x:Nat) :
    mass (fun z=>if z=x then 1 else 0) T = if x∈T then 1 else 0 := by
  rw [←key_mass _ bst (Top.self _)]
  simp [keys_mem]

private theorem uniq_flag {α:Type} (L:List α) (pred:α→Prop) [DecidablePred pred]
    (one:(L.map (fun p=>if pred p then 1 else 0)).sum=1) :
    ∃!p,p∈L ∧ pred p := by
  induction L with
  | nil=>simp at one
  | cons a l ih=>
    by_cases b:pred a
    · have tail:(l.map (fun p=>if pred p then 1 else 0)).sum=0:=by simpa [b] using one
      refine ⟨a,⟨.head _,b⟩,?_⟩
      intro q qm
      rcases List.mem_cons.1 qm.1 with e|inL
      · exact e
      · have no:=List.sum_eq_zero_iff.1 tail _ (List.mem_map_of_mem inL (f:=fun p=>if pred p then 1 else 0))
        simp [qm.2] at no
    · have tail:(l.map (fun p=>if pred p then 1 else 0)).sum=1:=by simpa [b] using one
      obtain ⟨w,wm,only⟩:=ih tail
      refine ⟨w,⟨.tail _ wm.1,wm.2⟩,?_⟩
      intro q qm
      rcases List.mem_cons.1 qm.1 with rfl|inL
      · exact (b qm.2).elim
      · exact only q ⟨inL,qm.2⟩

def Owns (T:Tree) (p:Piece) (x:Nat) := p∈all T ∧ x∈p.top

theorem owns_unique (T:Tree) (bst:T.IsBST) {x:Nat} (xm:x∈T) : ∃!p,Owns T p x := by
  have mm:=parts_mass (Nat.log base T.num_nodes) T (fun z=>if z=x then 1 else 0)
  change ((all T).map (fun p=>mass (fun z=>if z=x then 1 else 0) p.top)).sum=_ at mm
  have e:=List.map_congr_left (l:=all T) (f:=fun p=>mass (fun z=>if z=x then 1 else 0) p.top)
    (g:=fun p=>if x∈p.top then 1 else 0) (fun p pm=>by
       have s:=(parts_spec _ _ (all_cap _) pm).1
       exact flag_mass _ (s.kept.ordered (subtree_ordered s.whole bst)) _)
  rw [e,flag_mass T bst x,ite_eq_left xm] at mm
  exact uniq_flag (all T) (fun p:Piece=>x∈p.top) mm

def owner (T:Tree) (x:Nat) : Piece := if h:∃p,Owns T p x then h.choose else default

theorem owner_eq {T:Tree} (bst:T.IsBST) {x:Nat} {p:Piece} (own:Owns T p x) : owner T x=p := by
  have spec:=(parts_spec _ _ (all_cap _) own.1).1
  have uniq:=owns_unique T bst (spec.whole.key_mem (spec.kept.retains own.2))
  simpa only [owner,dite_eq_left uniq.exists] using uniq.unique (Classical.choose_spec uniq.exists) own

theorem owner_spec {T:Tree} {x:Nat} (bst:T.IsBST) (xm:x∈T) : Owns T (owner T x) x := by
  have ex:=(owns_unique T bst xm).exists
  simpa [owner,ex] using ex.choose_spec

theorem name_in_top {T:Tree} {p:Piece} (m:p∈all T) : p.name∈p.top := by
  have c:=(parts_spec _ _ (all_cap _) m).1
  obtain ⟨A,K,j⟩:=p
  cases c.kept with
  | empty=>exact (c.live rfl).elim
  | grow=>exact Mem.here

theorem name_unique {T:Tree} (bst:T.IsBST) {p q:Piece} (a:p∈all T) (b:q∈all T)
    (same:p.name=q.name) : p=q := by
  exact (owner_eq bst ⟨a,name_in_top a⟩).symm.trans (owner_eq bst ⟨b,same ▸ name_in_top b⟩)

def Parent (q p:Piece) := p.level<q.level ∧ q.top=sizeTop (threshold q.level) q.ambient ∧
  p.ambient∈gaps (threshold q.level) q.ambient

theorem parent_case (j:Nat) (T:Tree) (cap:T.num_nodes<threshold (j+1))
    {p:Piece} (pm:p∈parts j T) : p.ambient=T ∨ ∃q∈parts j T,Parent q p := by
  induction j generalizing T with
  | zero=>
    cases T with
    | nil=>simp [parts] at pm
    | node k l r=>obtain rfl:=List.mem_singleton.1 pm;exact .inl rfl
  | succ j ih=>
    rw [parts] at pm ⊢
    split at pm <;> rename_i test
    · simp only [ite_eq_left test]
      rcases List.mem_cons.1 pm with rfl|deep
      · exact .inl rfl
      · obtain ⟨G,gm,pm⟩:=List.mem_flatMap.1 deep
        have sub:=gap_spec _ gm
        rcases ih G sub.2.2 pm with main|⟨q,qm,prior⟩
        · exact .inr ⟨_,.head _,Nat.lt_succ_of_le (parts_spec j G sub.2.2 pm).2,rfl,main ▸ gm⟩
        · exact .inr ⟨q,.tail _ (List.mem_flatMap.2 ⟨G,gm,qm⟩),prior⟩
    · simpa [test] using ih T (Nat.lt_of_not_ge test) pm

def prevPiece (T:Tree) (p:Piece) : Piece :=
  if p.ambient=T then p else if h:∃q∈all T,Parent q p then h.choose else p

theorem root_prev {T:Tree} {p:Piece} (root:p.ambient=T) : prevPiece T p=p := by simp [prevPiece,root]

theorem parent_spec {T:Tree} {p:Piece} (m:p∈all T) (notRoot:p.ambient≠T) :
    prevPiece T p∈all T ∧ Parent (prevPiece T p) p := by
  have ex:∃q∈all T,Parent q p:=(parent_case _ T (all_cap T) m).resolve_left notRoot
  simpa [prevPiece,notRoot,ex] using ex.choose_spec

theorem parent_mem {T:Tree} {p:Piece} (m:p∈all T) : prevPiece T p∈all T := by
  by_cases root:p.ambient=T
  · rwa [root_prev root]
  · exact (parent_spec m root).1

/-- Every surviving true rank is either on the cut or in a whole hanging subtree. -/
theorem gap_cover (u:Nat) {T:Tree} {x:Nat} (xm:x∈T) :
    x∈sizeTop u T ∨ ∃G∈gaps u T,x∈G := by
  induction T with
  | nil=>exact (not_mem_nil _ xm).elim
  | node k l r il ir=>
    rw [gaps,sizeTop];split
    · rcases mem_node_iff.1 xm with rfl|lo|hi
      · exact .inl .here
      · rcases il lo with got|⟨G,gm,xg⟩
        · exact .inl (.left got)
        · exact .inr ⟨G,List.mem_append_left _ gm,xg⟩
      · rcases ir hi with got|⟨G,gm,xg⟩
        · exact .inl (.right got)
        · exact .inr ⟨G,List.mem_append_right _ gm,xg⟩
    · exact .inr ⟨_,by simp,xm⟩

theorem gaps_disjoint (u:Nat) {T G F:Tree} (bst:T.IsBST) (gm:G∈gaps u T) (fm:F∈gaps u T)
    {y:Nat} (yg:y∈G) (yf:y∈F) : G=F := by
  induction T with
  | nil=>simp [gaps] at gm
  | node k l r il ir=>
    rw [gaps] at gm fm
    split at gm <;> rename_i test
    · rw [ite_eq_left test] at fm
      rcases List.mem_append.1 gm with gl|gr <;> rcases List.mem_append.1 fm with fl|fr
      · exact il (IsBST_left_of_IsBST bst) gl fl
      · have l:=lt_of_IsBST_left _ _ _ bst ((gap_spec _ gl).1.key_mem yg)
        have r:=gt_of_IsBST_right _ _ _ bst ((gap_spec _ fr).1.key_mem yf)
        omega
      · have l:=lt_of_IsBST_left _ _ _ bst ((gap_spec _ fl).1.key_mem yf)
        have r:=gt_of_IsBST_right _ _ _ bst ((gap_spec _ gr).1.key_mem yg)
        omega
      · exact ir (IsBST_right_of_IsBST bst) gr fr
    · rw [ite_eq_right test] at fm
      exact (List.mem_singleton.1 gm).trans (List.mem_singleton.1 fm).symm

#print axioms owns_unique
#print axioms parent_case
#print axioms gaps_disjoint
end
end SplayLaminar.Preorder.Retained.Geometric
