import SplayTraversal.PartialCuts
import SplayTraversal.SupportedExterior
import SplayTraversal.GapBlockArithmetic

/-! Disjoint restart stocks for the product of the low-run lengths. -/
namespace SplayTraversal.Physical.Gap.Block
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section

/-- Physical names on the root-to-external-leaf search for the cut before b. -/
def gapKeys (b : Nat) : BinaryTree Nat → List Nat
  | .nil => []
  | .node k l r => k :: if k<b then gapKeys b r else gapKeys b l

theorem gap_mem {b z : Nat} {T : BinaryTree Nat} (h : z∈gapKeys b T) : z∈T := by
  induction T with
  | nil => simp [gapKeys] at h
  | node k l r hl hr =>
    rw [gapKeys,List.mem_cons] at h
    rcases h with e|e
    · exact e ▸ .here
    · split at e
      · exact .right (hr e)
      · exact .left (hl e)

theorem gap_nodup (b : Nat) (T : BinaryTree Nat) (bst : T.IsBST) : (gapKeys b T).Nodup := by
  induction T with
  | nil => simp [gapKeys]
  | node k l r il ir =>
    by_cases side:k<b
    · simp only [gapKeys,ite_eq_left side,List.nodup_cons]
      exact ⟨fun h=>(lt_irrefl _) (gt_of_IsBST_right _ _ _ bst (gap_mem h)),ir (IsBST_right_of_IsBST bst)⟩
    · simp only [gapKeys,ite_eq_right side,List.nodup_cons]
      exact ⟨fun h=>(lt_irrefl _) (lt_of_IsBST_left _ _ _ bst (gap_mem h)),il (IsBST_left_of_IsBST bst)⟩

/-- Every low on a freshly divided wall is in the actual path to the high
request, in one prefix. The low prefix has no gaps with high entries. -/
theorem fresh_path {T R : BinaryTree Nat} {b x : Nat} (whole : WholeSubtree R T)
    (bst : T.IsBST) (xi : x∈R) (high : ∀z∈R,b≤z) (cover : ∀z∈T,b≤z→z∈R) :
    ∃L U : List Nat, gapKeys b T=L++U ∧ (∀z∈L,z<b ∧ z∈visited T x) ∧ (∀z∈U,b≤z) := by
  induction whole with
  | root =>
    exact ⟨[],gapKeys b R,rfl,by simp,fun z zm=>high z (gap_mem zm)⟩
  | @left k l r sub ih =>
    have low:k<b:=lt_of_not_ge (fun hi=>(lt_irrefl k)
      (lt_of_IsBST_left _ _ _ bst (sub.key_mem (cover k .here hi))))
    have xk:=lt_of_IsBST_left _ _ _ bst (sub.key_mem xi)
    have bx:=high x xi
    omega
  | @right k l r sub ih =>
    have low:k<b:=lt_of_not_ge (fun hi=>(lt_irrefl k)
      (gt_of_IsBST_right _ _ _ bst (sub.key_mem (cover k .here hi))))
    have kx:=gt_of_IsBST_right _ _ _ bst (sub.key_mem xi)
    obtain ⟨L,U,split,lows,highs⟩:=ih (IsBST_right_of_IsBST bst)
      (fun z m=>cover z (.right m))
    refine ⟨k::L,U,by simp [gapKeys,low,split],?_,highs⟩
    intro z zm;rcases List.mem_cons.1 zm with eq|within
    · subst z;simp [visited,kx.ne',not_lt_of_ge kx.le,low]
    · obtain ⟨zl,seen⟩:=lows z within
      exact ⟨zl,by simp [visited,kx.ne',not_lt_of_ge kx.le,seen]⟩

theorem older_root {k b : Nat} {l r R : BinaryTree Nat}
    (bst : (node k l r).IsBST) (whole : WholeSubtree R (node k l r))
    (high : ∀z∈R,b≤z) (cover : ∀z∈(node k l r : BinaryTree Nat),b≤z→z∈R)
    {y : Nat} (live : y∈gapKeys b (node k l r)) (low : y<b) : k≤y := by
  by_cases left:k<b
  · rw [gapKeys,ite_eq_left left,List.mem_cons] at live
    rcases live with e|right
    · omega
    · exact (gt_of_IsBST_right _ _ _ bst (gap_mem right)).le
  · have mem:=cover k .here (by omega)
    have all:R=node k l r:=by
      cases whole with
      | root=>rfl
      | left sub => exact ((lt_irrefl k) (lt_of_IsBST_left _ _ _ bst (sub.key_mem mem))).elim
      | right sub => exact ((lt_irrefl k) (gt_of_IsBST_right _ _ _ bst (sub.key_mem mem))).elim
    exact ((high y (all ▸ gap_mem live)).not_gt low).elim

def band (keys : Finset Nat) (b a : Nat) := keys.filter (fun k=>b≤k ∧ k<a)

theorem band_sum {m : Nat} (keys : Finset Nat) (b : Fin (m+1)→Nat) (mono : Monotone b) :
    (∑i : Fin m,(band keys (b i.castSucc) (b i.succ)).card) ≤ keys.card := by
  classical
  let f:=fun i : Fin m=>band keys (b i.castSucc) (b i.succ)
  have separate (i j : Fin m) (h:i<j) : Disjoint (f i) (f j) := by
    apply Finset.disjoint_left.mpr
    intro z zi zj
    have stop:= (mem_filter.1 zi).2.2
    have begin':= (mem_filter.1 zj).2.1
    have order:i.succ≤j.castSucc:=h
    have mid:=mono order
    omega
  have pair : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint f := by
    intro i _ j _ ij
    rcases lt_or_gt_of_ne ij with before|after
    · exact separate i j before
    · exact (separate j i after).symm
  have within:univ.biUnion f ⊆ keys:=by
    intro z zm;obtain ⟨i,_,inc⟩:=mem_biUnion.1 zm
    exact (mem_filter.1 inc).1
  simpa [card_biUnion pair,f] using Finset.card_le_card within

/-- Boundary of the immediately preceding request, zero before the first. -/
def previous {m : Nat} (w : Fin m→Nat) : Fin (m+1)→Nat := Fin.cases 0 (boundary w)

@[simp] theorem previous_zero {m : Nat} (w : Fin m→Nat) : previous w 0=0 := rfl

@[simp] theorem previous_succ {m : Nat} (w : Fin m→Nat) (i : Fin m) :
    previous w i.succ=boundary w i := Fin.cases_succ ..

theorem previous_mono {m : Nat} (w : Fin m→Nat) (avoid : Avoid231 w) (distinct : Function.Injective w) :
    Monotone (previous w) := by
  intro i j le
  cases i using Fin.cases with
  | zero => exact Nat.zero_le _
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero _) ((Fin.succ_pos i).trans_le le))
    | succ j => simpa using (boundary_mono w avoid distinct) (Fin.succ_le_succ_iff.1 le)

theorem disjoint_stock {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat)
    (av : Avoid231 w) (distinct : Function.Injective w) :
    (∑i : Fin m,(band (staticSupport T w) (previous w i.castSucc) (boundary w i)).card)
      ≤(staticSupport T w).card := by
  simpa using band_sum (staticSupport T w) (previous w) (previous_mono w av distinct)

theorem change_stock_on {m : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w)
    (i : Fin m) (change : previous w i.castSucc<boundary w i) :
    ∀Z : Finset Nat,
    (∀L U : List Nat,gapKeys (boundary w i) (splaySeq T w i.castSucc)=L++U →
      (∀z∈L,z<boundary w i) → ∀z∈L,z∈visited (splaySeq T w i.castSucc) (w i)→z∈Z) →
    ∃L U : List Nat,
      gapKeys (boundary w i) (splaySeq T w i.castSucc)=L++U ∧
      (∀z∈L,z<boundary w i) ∧ (∀z∈U,boundary w i≤z) ∧
      L.length≤(band Z (previous w i.castSucc) (boundary w i)).card := by
  intro Z eligible
  have first (j : Fin m) (ji : j < i) : boundary w j<boundary w i := by
    have order:j.succ≤ i.castSucc:=ji
    have prev:=previous_mono w av distinct order
    rw [previous_succ] at prev
    exact prev.trans_lt change
  obtain ⟨R,site,high,cover⟩:=change_subtree w bst has distinct i (by omega) first
  have bi:=seq_bst bst w i.castSucc
  have xx:=cover (w i) (seq_member (has i) _ _) (boundary_le w i)
  obtain ⟨L,U,path,lows,highs⟩:=fresh_path site bi xx high cover
  refine ⟨L,U,path,fun z zm=>(lows z zm).1,highs,?_⟩
  have distinctNames:=gap_nodup (boundary w i) _ bi
  rw [path,List.nodup_append] at distinctNames
  rw [←List.toFinset_card_of_nodup distinctNames.1]
  apply card_le_card
  intro z inc
  have zl:=List.mem_toFinset.1 inc
  obtain ⟨low,visitedNow⟩:=lows z zl
  have funded:=eligible L U path (fun k km=>(lows k km).1) z zl visitedNow
  refine mem_filter.2 ⟨funded,?_,low⟩
  by_cases start:i.val=0
  · have eq:i.castSucc=0:=Fin.ext start
    rw [eq,previous_zero];omega
  · let u:Fin m:=⟨i.val-1,by omega⟩
    have atNext:u.succ=i.castSucc:=by apply Fin.ext;dsimp [u];omega
    obtain ⟨l,r,top⟩:=splay_root_of_contains' (splaySeq T w u.castSucc) (w u)
      (seq_bst bst w _) (seq_member (has u) _ _)
    have root:splaySeq T w i.castSucc=.node (w u) l r:=by
      rw [←atNext,splaySeq_succ,top]
    have on:z∈gapKeys (boundary w i) (splaySeq T w i.castSucc):=path ▸ List.mem_append_left _ zl
    rw [root] at site bi cover on
    have floor:=older_root bi site high cover on low
    rw [←atNext,previous_succ]
    exact (boundary_le w u).trans floor

theorem change_stock {m : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w)
    (i : Fin m) (change : previous w i.castSucc<boundary w i) :
    ∃L U : List Nat,
      gapKeys (boundary w i) (splaySeq T w i.castSucc)=L++U ∧
      (∀z∈L,z<boundary w i) ∧ (∀z∈U,boundary w i≤z) ∧
      L.length≤(band (staticSupport T w) (previous w i.castSucc) (boundary w i)).card := by
  apply change_stock_on w bst has av distinct i change (staticSupport T w)
  intro L U path low z zl visitedNow
  obtain ⟨j,_,_,eh⟩:=(static_footprint w bst has 0 (Fin.last m) z).1 ⟨i,Nat.zero_le _,i.isLt,visitedNow⟩
  exact mem_biUnion.2 ⟨j,mem_univ _,List.mem_toFinset.2 eh⟩

end
end SplayTraversal.Physical.Gap.Block
