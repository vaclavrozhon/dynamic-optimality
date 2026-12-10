import TraversalPublic.GreedySplit
import TraversalPublic.GreedySpecification

/-! Executable split at a named inorder rank. Any permutation of the
starting ranks is accepted, including words that alternate daughters. -/
namespace TraversalReview.GreedySplit

structure Part where
  low : Nat
  heights : List Int
  deriving Repr

def Part.has (a : Part) (x : Nat) : Prop := a.low≤x ∧ x<a.low+a.heights.length
instance (a : Part) (x : Nat) : Decidable (a.has x) := by unfold Part.has; infer_instance

def locate (x : Nat) : List Part → Option (Part × List Part)
  | [] => none
  | a::as => if a.has x then some (a,as) else
      (locate x as).map (fun (b,rest)=>(b,a::rest))

def divide (s : Int) (x : Nat) (a : Part) : Part × Part × Nat :=
  let k:=x-a.low
  let old:=a.heights[k]?.getD 0
  let left:=leftRay s old (a.heights.take k)
  let right:=rightRay s old (a.heights.drop (k+1))
  (⟨a.low,left⟩,⟨x+1,right⟩,1+left.count s+right.count s)

/-- Returns (accepted requests, geometric points); stops if the requested rank is gone. -/
def evaluate (s : Int) (F : List Part) : List Nat → Nat × Nat
  | [] => (0,0)
  | x::w =>
    match locate x F with
    | none => (0,0)
    | some (a,rest) =>
      let (l,r,fee):=divide s x a
      let (m,c):=evaluate (s+1) (l::r::rest) w
      (m+1,fee+c)

private theorem located {x : Nat} {a : Part} {F rest : List Part}
    (yes : locate x F=some (a,rest)) : F.Perm (a::rest) ∧ a.has x := by
  induction F generalizing rest with
  | nil => simp [locate] at yes
  | cons b F ih =>
    by_cases hit:b.has x
    · simp [locate,hit] at yes
      obtain ⟨rfl,rfl⟩:=yes
      exact ⟨.refl _,hit⟩
    · generalize prev:locate x F=out
      cases out with
      | none => simp [locate,hit,prev] at yes
      | some p =>
        obtain ⟨d,tail⟩:=p
        simp [locate,hit,prev] at yes
        obtain ⟨rfl,rfl⟩:=yes
        obtain ⟨perm,valid⟩:=ih prev
        exact ⟨(perm.cons _).trans (.swap ..),valid⟩

private theorem found {x : Nat} {F : List Part} (m : ∃a∈F,a.has x) :
    ∃a rest,locate x F=some (a,rest) := by
  induction F with
  | nil => simp at m
  | cons a F ih =>
    by_cases hit:a.has x
    · exact ⟨a,F,by simp [locate,hit]⟩
    obtain ⟨b,bm,bh⟩:=m
    rcases List.mem_cons.mp bm with rfl|inside
    · exact (hit bh).elim
    obtain ⟨c,rest,eq⟩:=ih ⟨b,inside,bh⟩
    exact ⟨c,a::rest,by simp [locate,hit,eq]⟩

private theorem physical (s : Int) (F : List Part) (w : List Nat) :
    Run s (F.map Part.heights) (evaluate s F w).1 (evaluate s F w).2 := by
  induction w generalizing s F with
  | nil => exact .stop _ _
  | cons x w ih =>
    generalize eq:locate x F=o
    cases o with
    | none => simpa [evaluate,eq] using Run.stop s (F.map Part.heights)
    | some ab =>
      obtain ⟨a,rest⟩:=ab
      obtain ⟨perm,valid⟩:=located eq
      have within:x-a.low<a.heights.length:=by unfold Part.has at valid;omega
      let k:=x-a.low
      let old:=a.heights[k]?.getD 0
      have split:a.heights=a.heights.take k ++old::a.heights.drop (k+1):=by
        simp [k,old,List.getElem?_eq_getElem within]
      have choose:(F.map Part.heights).Perm
          ((a.heights.take k++old::a.heights.drop (k+1))::rest.map Part.heights) := by
        rw [←split]
        exact perm.map Part.heights
      let l:Part:=⟨a.low,leftRay s old (a.heights.take k)⟩
      let r:Part:=⟨x+1,rightRay s old (a.heights.drop (k+1))⟩
      have child:=ih (s+1) (l::r::rest)
      simpa only [evaluate,eq,divide,k,old,l,r,List.map_cons] using
        (Run.split s old (a.heights.take k) (a.heights.drop (k+1)) _ _ _ _ choose child)

private theorem accepted (s : Int) (F : List Part) (w : List Nat) (nd : w.Nodup)
    (live : ∀y∈w,∃a∈F,a.has y) : (evaluate s F w).1=w.length := by
  induction w generalizing s F with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨a,rest,eq⟩:=found (live x List.mem_cons_self)
    obtain ⟨perm,valid⟩:=located eq
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp nd
    let k:=x-a.low
    let old:=a.heights[k]?.getD 0
    let l:Part:=⟨a.low,leftRay s old (a.heights.take k)⟩
    let r:Part:=⟨x+1,rightRay s old (a.heights.drop (k+1))⟩
    have cut:k<a.heights.length:=by unfold Part.has at valid;dsimp [k];omega
    have newLive:∀y∈w,∃p∈l::r::rest,p.has y := by
      intro y ym
      have ne:y≠x:=fun h=>fresh (h ▸ ym)
      obtain ⟨p,pm,ph⟩:=live y (List.mem_cons_of_mem _ ym)
      rcases List.mem_cons.mp (perm.mem_iff.mp pm) with rfl|other
      · unfold Part.has at valid ph ⊢
        rcases lt_or_gt_of_ne ne with lt|gt
        · refine ⟨l,List.mem_cons_self,?_⟩
          simp [l,leftRay,List.length_take,Nat.min_eq_left cut.le,k]
          omega
        · refine ⟨r,by simp,?_⟩
          simp [r,rightRay,List.length_drop,k]
          omega
      · exact ⟨p,by simp [other],ph⟩
    have tail:=ih (s+1) _ nd newLive
    simpa only [evaluate,eq,divide,k,old,l,r,List.length_cons] using congrArg Nat.succ tail

/-- A concrete chronological request list, with any distinct valid inorder ranks.
A complete permutation has exactly n requests and hence has total work Θ(n). -/
theorem permutation_bound :
    ∃ C : Nat, ∀(s:Int)(hs:List Int)(w:List Nat),
      (∀v∈hs,v<s) → w.Nodup → (∀x∈w,x<hs.length) →
      let out:=evaluate s [⟨0,hs⟩] w
      out.1=w.length ∧ w.length≤out.2 ∧ out.2≤C*hs.length := by
  obtain ⟨C,bound⟩:=arbitrary_interleaving
  refine ⟨C,?_⟩
  intro s hs w cold nd inRange
  let F:List Part:=[⟨0,hs⟩]
  have legal:∀y∈w,∃p∈F,p.has y := by
    intro y ym
    exact ⟨⟨0,hs⟩,List.mem_cons_self,by simpa [Part.has] using inRange y ym⟩
  have full:=accepted s F w nd legal
  have price:=bound s hs _ _ cold (physical s F w)
  exact ⟨full,full ▸ price.1,price.2⟩

/-- Geometric cost on the integer-labelled starting BST and the supplied word of split keys. -/
def fromTree (P : BinaryTree Int) (xs : List Int) : Nat × Nat :=
  let ks:=P.toKeyList
  let height:=Greedy.height P
  let hs:=ks.map (fun y => (height : Int)-Greedy.depth P y)
  evaluate ((height : Int)+1) [⟨0,hs⟩] (xs.map ks.idxOf)

/-- Every permutation of the actual keys of an arbitrary starting BST, with no balancing assumption. -/
theorem every_permutation :
    ∃ C : Nat, ∀ (P : BinaryTree Int) (xs : List Int), P.IsBST → xs.Perm P.toKeyList →
      (fromTree P xs).1=P.num_nodes ∧ P.num_nodes≤(fromTree P xs).2 ∧
      (fromTree P xs).2≤C*P.num_nodes := by
  obtain ⟨C,upper⟩:=permutation_bound
  refine ⟨C,?_⟩
  intro P xs bst perm
  let ks:=P.toKeyList
  let hs:=ks.map (fun y => (Greedy.height P : Int)-Greedy.depth P y)
  let w:=xs.map ks.idxOf
  have lengthHS : hs.length=P.num_nodes:=by
    simp [hs,ks,BinaryTree.num_nodes_eq_length_toKeyList]
  have lengthW : w.length=P.num_nodes:=by
    simpa [w,BinaryTree.num_nodes_eq_length_toKeyList] using perm.length_eq
  have all (x:Int) (m:x∈xs) : x∈ks := perm.mem_iff.mp m
  have nd : w.Nodup := by
    have original:=perm.nodup_iff.mpr ((SplayTree.IsBST_iff_toKeyList_sorted P).mp bst).nodup
    exact original.map_on (fun x xm y _ eq=>(List.idxOf_inj (all x xm)).mp eq)
  have valid : ∀x∈w,x<hs.length := by
    intro x xm
    obtain ⟨y,ym,rfl⟩:=List.mem_map.mp xm
    simpa [hs] using List.idxOf_lt_length_of_mem (all y ym)
  have cold : ∀v∈hs,v<(Greedy.height P : Int)+1 := by
    intro v vm
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp vm
    omega
  have exactRun : fromTree P xs = evaluate ((Greedy.height P : Int)+1) [⟨0,hs⟩] w := by rfl
  rw [exactRun]
  simpa only [lengthHS,lengthW] using upper _ hs w cold nd valid

end TraversalReview.GreedySplit
#print axioms TraversalReview.GreedySplit.permutation_bound
#print axioms TraversalReview.GreedySplit.every_permutation
