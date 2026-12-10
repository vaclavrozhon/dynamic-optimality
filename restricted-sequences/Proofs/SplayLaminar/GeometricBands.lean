import SplayLaminar.RetainedCut

/-! Exact ordinary input subtrees for the partition by logarithmic size.
A gap is a complete original subtree and retains its actual binary shape.
Each emitted top has at most 1023 forks regardless of the height of its
unary paths. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayTraversal.Public (forks occupied)
noncomputable section

abbrev base : Nat := 1024
def threshold (j : Nat) := base^j

def sizeTop (u : Nat) : Tree→Tree
  | .nil => .nil
  | t@(.node x l r) =>
    if u≤t.num_nodes then .node x (sizeTop u l) (sizeTop u r) else .nil

def gaps (u : Nat) : Tree→List Tree
  | .nil => []
  | t@(.node _ l r) => if u≤t.num_nodes then gaps u l ++ gaps u r else [t]

theorem top_true (u:Nat) (T:Tree) : Top (sizeTop u T) T := by
  induction T with
  | nil => exact .empty _
  | node x l r il ir => rw [sizeTop];split;exact .grow il ir;exact .empty _

theorem gap_spec (u:Nat) {T G:Tree} (m:G∈gaps u T) :
    WholeSubtree G T ∧ G≠.nil ∧ G.num_nodes<u := by
  induction T with
  | nil => simp [gaps] at m
  | node x l r il ir =>
    rw [gaps] at m
    split at m
    · rcases List.mem_append.1 m with ml|mr
      · obtain ⟨s,n,b⟩:=il ml;exact ⟨.left s,n,b⟩
      · obtain ⟨s,n,b⟩:=ir mr;exact ⟨.right s,n,b⟩
    · obtain rfl:=List.mem_singleton.1 m
      exact ⟨.root,by simp,by omega⟩

private def leaves : Tree→Nat
  | .nil => 0
  | .node _ l r => max 1 (leaves l+leaves r)

private theorem leaf_identity (T:Tree) : leaves T=(SplayTraversal.Public.forks T).length+(occupied T).toNat := by
  induction T with
  | nil => rfl
  | node x l r il ir =>
    rw [leaves,il,ir]
    cases l <;> cases r <;> simp [SplayTraversal.Public.forks,occupied] <;> omega

private theorem leaves_cut (u:Nat) (T:Tree) : leaves (sizeTop u T)*u≤T.num_nodes := by
  induction T with
  | nil => simp [sizeTop,leaves]
  | node x l r il ir =>
    rw [sizeTop]
    split
    next h =>
      rw [leaves]
      by_cases pos:1≤leaves (sizeTop u l)+leaves (sizeTop u r)
      · rw [max_eq_right pos,Nat.add_mul];simp only [num_nodes_node];omega
      · rw [max_eq_left (by omega),Nat.one_mul];exact h
    next => simp [leaves]

theorem top_forks (u:Nat) (T:Tree) : (forksOf (sizeTop u T)).card*u≤T.num_nodes := by
  have small : (forksOf (sizeTop u T)).card≤leaves (sizeTop u T):=by
    rw [leaf_identity];exact (List.toFinset_card_le _).trans (Nat.le_add_right _ _)
  exact (Nat.mul_le_mul_right _ small).trans (leaves_cut u T)

theorem partition_mass (u:Nat) (f:Nat→Nat) (T:Tree) :
    mass f T=mass f (sizeTop u T)+((gaps u T).map (mass f)).sum := by
  induction T with
  | nil => simp [mass,sizeTop,gaps,SplayPath.preorder]
  | node x l r il ir =>
    simp only [sizeTop,gaps]
    split
    · simp only [mass,SplayPath.preorder,List.map_append,List.map_cons,List.sum_cons,List.sum_append] at *
      omega
    · simp [mass,SplayPath.preorder]

theorem gap_nodes (u:Nat) (T:Tree) : ((gaps u T).map BinaryTree.num_nodes).sum≤T.num_nodes := by
  induction T with
  | nil => simp [gaps]
  | node x l r il ir =>
    rw [gaps]
    split
    · simp only [List.map_append,List.sum_append,num_nodes_node];omega
    · simp

structure Piece where
  ambient : Tree
  top : Tree
  level : Nat
  deriving DecidableEq

def parts : Nat→Tree→List Piece
  | 0,.nil=>[]
  | 0,t@(.node _ _ _)=>[⟨t,t,0⟩]
  | j+1,t=> if threshold (j+1)≤t.num_nodes
            then ⟨t,sizeTop (threshold (j+1)) t,j+1⟩::
                (gaps (threshold (j+1)) t).flatMap (parts j)
            else parts j t

def all (T:Tree) := parts (Nat.log base T.num_nodes) T

private theorem threshold_pos (j:Nat) : 0<threshold j:=by simp [threshold]
theorem all_cap (T:Tree) : T.num_nodes<threshold (Nat.log base T.num_nodes+1) :=
  Nat.lt_pow_succ_log_self (by decide) _

structure Correct (T:Tree) (p:Piece) : Prop where
  whole : WholeSubtree p.ambient T
  kept : Top p.top p.ambient
  live : p.top≠.nil
  lower : threshold p.level≤p.ambient.num_nodes
  upper : p.ambient.num_nodes<threshold (p.level+1)
  forks : (forksOf p.top).card<base

private theorem full_forks (T:Tree) : (forksOf T).card≤T.num_nodes := by
  have s: (SplayTraversal.Public.forks T).length≤(SplayPath.preorder T).length:=(SplayTraversal.Public.forks_sublist T).length_le
  rw [(SplayPath.preorder_perm T).length_eq,←num_nodes_eq_length_toKeyList] at s
  exact (List.toFinset_card_le _).trans s

theorem parts_spec (j:Nat) (T:Tree) (cap:T.num_nodes<threshold (j+1)) {p:Piece}
    (m:p∈parts j T) : Correct T p ∧ p.level≤j := by
  induction j generalizing T with
  | zero =>
    cases T with
    | nil => simp [parts] at m
    | node x l r =>
      obtain rfl:=List.mem_singleton.1 m
      exact ⟨⟨.root,Top.self _,by simp,by simp [threshold];omega,cap,(full_forks _).trans_lt cap⟩,le_rfl⟩
  | succ j ih =>
    rw [parts] at m
    split at m
    next large =>
      rcases List.mem_cons.1 m with eq|nested
      · subst p
        have alive : sizeTop (threshold (j+1)) T≠.nil:=by
          cases T with
          | nil => have pos:=threshold_pos (j+1);simp at large;omega
          | node x l r=>simp only [sizeTop,ite_eq_left large];simp
        have few:=top_forks (threshold (j+1)) T
        have cap':T.num_nodes<base*threshold (j+1):=by simpa [threshold,pow_succ,Nat.mul_comm] using cap
        have less: (forksOf (sizeTop (threshold (j+1)) T)).card<base:=
          Nat.lt_of_mul_lt_mul_right (few.trans_lt cap')
        exact ⟨⟨.root,top_true _ _,alive,large,cap,less⟩,le_rfl⟩
      · obtain ⟨G,gm,pm⟩:=List.mem_flatMap.1 nested
        have sub:=gap_spec _ gm
        obtain ⟨st,level⟩:=ih G sub.2.2 pm
        exact ⟨{st with whole:=trans_whole st.whole sub.1},by omega⟩
    next tiny =>
      obtain ⟨st,level⟩:=ih T (Nat.lt_of_not_ge tiny) m
      exact ⟨st,by omega⟩

private theorem pool_le {α β:Type} (L:List α) (items:α→List β) (f:β→Nat) (budget:α→Nat)
    (bound:∀u∈L,((items u).map f).sum≤budget u) :
    ((L.flatMap items).map f).sum≤(L.map budget).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (bound _ (.head _)) (ih (fun q m=>bound _ (.tail _ m)))

private theorem pool_eq {α β:Type} (L:List α) (items:α→List β) (f:β→Nat) (budget:α→Nat)
    (bound:∀u∈L,((items u).map f).sum=budget u) :
    ((L.flatMap items).map f).sum=(L.map budget).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact congrArg₂ (·+·) (bound _ (.head _)) (ih (fun q m=>bound _ (.tail _ m)))

theorem parts_mass (j:Nat) (T:Tree) (f:Nat→Nat) :
    ((parts j T).map (fun p=>mass f p.top)).sum=mass f T := by
  induction j generalizing T with
  | zero=>cases T <;> simp [parts,mass,SplayPath.preorder]
  | succ j ih=>
    rw [parts];split
    · simp only [List.map_cons,List.sum_cons]
      rw [pool_eq _ _ _ (mass f) (fun u _=>ih u)]
      exact (partition_mass _ _ _).symm
    · exact ih T

theorem level_population (j:Nat) (T:Tree) (cap:T.num_nodes<threshold (j+1)) (i:Nat) :
    ((parts j T).map (fun p=>if p.level=i then p.ambient.num_nodes else 0)).sum≤T.num_nodes := by
  induction j generalizing T with
  | zero => cases T <;> simp [parts] <;> split <;> omega
  | succ j ih =>
    rw [parts];split
    next large =>
      simp only [List.map_cons,List.sum_cons]
      by_cases eq:j+1=i
      · subst i
        have no : ∀p∈(gaps (threshold (j+1)) T).flatMap (parts j),p.level≠j+1:=by
          intro p pm;obtain ⟨G,gm,pm⟩:=List.mem_flatMap.1 pm
          have ll:=(parts_spec j G (gap_spec _ gm).2.2 pm).2
          omega
        have zero:=List.map_congr_left (f:=fun p:Piece=>if p.level=j+1 then p.ambient.num_nodes else 0)
          (g:=fun _=>0) (fun p pm=>ite_eq_right (no p pm))
        rw [zero];simp
      · simp only [ite_eq_right eq,Nat.zero_add]
        exact (pool_le _ _ _ _ (fun G gm=>ih G (gap_spec _ gm).2.2)).trans (gap_nodes _ _)
    next tiny=>exact ih T (Nat.lt_of_not_ge tiny)

#print axioms parts_spec
#print axioms level_population
end
end SplayLaminar.Preorder.Retained.Geometric
