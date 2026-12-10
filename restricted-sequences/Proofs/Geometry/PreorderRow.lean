import Geometry.PreorderTrace

namespace DequeSplit
open DequeHeights DequePathSearch

/-- Current full dictionary, with the completed lower prefix stored from its
near end. Only the middle interval belongs to the current split component. -/
def dict (p a r : List Int) := p.reverse++a++r

def outLeft (t x : Int) (L P : List Int) := scanFrom t (L.reverse.foldl max x) P

def outRight (t x : Int) (D R : List Int) := scanFrom t (D.foldl max x) R

theorem ordinary_row (s : Int) (P L : List Int) (x : Int) (D R : List Int) :
    searchAt s (dict P (L++x::D) R) (P.length+L.length) =
      (outLeft s x L P).reverse ++ scanBack s x L ++
        s :: (scanFrom s x D ++ outRight s x D R) := by
  have eq := DequePathSearch.searchAt_split s (P.reverse++L) x (D++R)
  simpa [dict,searchRow,outLeft,outRight,scanBack,List.append_assoc,scan_append] using eq

theorem ordinary_row_price (s : Int) (P L : List Int) (x : Int) (D R : List Int) :
    (searchAt s (dict P (L++x::D) R) (P.length+L.length)).count s =
      1+(scanBack s x L).count s+(scanFrom s x D).count s+
      (outLeft s x L P).count s+(outRight s x D R).count s := by
  rw [ordinary_row]; simp [List.count_append]; omega

theorem split_exists (l r : Nat) (a : List Int) (len : a.length=l+1+r) :
    ∃ L x D,a=L++x::D ∧ L.length=l ∧ D.length=r := by
  have low : l≤a.length := by omega
  have n : (a.drop l).length=1+r := by simp [len]; omega
  cases eq : a.drop l with
  | nil => simp [eq] at n; omega
  | cons x D =>
    refine ⟨a.take l,x,D,?_,by simp [Nat.min_eq_left low],?_⟩
    · rw [←eq]; exact (List.take_append_drop ..).symm
    · simp [eq] at n; omega

/-- Accounting at a frame's entry and exit. The lower skyline on all
settled keys carries its credit into the next right-sibling call. -/
structure Return (T : Tree) (t : Int) (P A R : List Int) (P' R' : List Int) : Prop where
  state : advance t (dict P A R) (T.preorder P.length)=P'.reverse++R'
  prefixLength : P'.length=P.length+T.size
  tail : SameTail R R'
  guard : Guarded R'
  fresh : Below (t+T.size) (P'.reverse++R')
  included : (T.label t).cost A ≤ searchCost t (dict P A R) (T.preorder P.length)
  charged : searchCost t (dict P A R) (T.preorder P.length)+DequeBlocks.leftSize P' ≤
    (T.label t).cost A+DequeBlocks.leftSize P + 3*T.size

private theorem empty_return (t : Int) (P R : List Int) (old : Below t (dict P [] R)) (guard : Guarded R) :
    Return .nil t P [] R P R := by
  refine ⟨by simp [advance,Tree.preorder,dict],by simp [Tree.size],.refl R,guard,?_,?_,?_⟩
  · simpa [Tree.size,dict] using old
  · simp [Tree.label,Tree.cost,searchCost,Tree.preorder]
  · simp [Tree.label,Tree.cost,searchCost,Tree.preorder,Tree.size]

set_option maxHeartbeats 1000000 in
/-- Ordinary static Greedy executes each split inside the true component;
all extra touches are paid from its right boundary and completed left prefix. -/
theorem preorder_return (T : Tree) (t : Int) (P A R : List Int) (n : A.length=T.size)
    (old : Below t (dict P A R)) (upperGuard : Guarded R) :
    ∃P' R',Return T t P A R P' R' := by
  induction T generalizing t P A R with
  | nil =>
    have e : A=[] := List.length_eq_zero_iff.mp n
    subst A; exact ⟨P,R,empty_return t P R old upperGuard⟩
  | node l s dir r ih jh =>
    obtain ⟨L,x,D,rfl,ln,rn⟩ := split_exists l.size r.size A n
    let L' := scanBack t x L
    let D' := scanFrom t x D
    let P₁ := outLeft t x L P
    let R₁ := outRight t x D R
    have pOld : Below t P := by intro v m; apply old; simp [dict,m]
    have lOld : Below t L := by intro v m; apply old; simp [dict,m]
    have dOld : Below t D := by intro v m; apply old; simp [dict,m]
    have rOld : Below t R := by intro v m; apply old; simp [dict,m]
    have pNew : Below (t+1) P₁ := scan_below _ _ _ pOld
    have lNew : Below (t+1) L' := back_below _ _ _ lOld
    have dNew : Below (t+1) D' := scan_below _ _ _ dOld
    have rNew : Below (t+1) R₁ := scan_below _ _ _ rOld
    have plen : P₁.length=P.length := by simp [P₁,outLeft]
    have llen : L'.length=l.size := by simp [L',scanBack,ln]
    have dlen : D'.length=r.size := by simp [D',rn]
    obtain ⟨rtail,rguard,rfee⟩ := scan_guard t (D.foldl max x) R rOld upperGuard
    change SameTail R R₁ at rtail; change Guarded R₁ at rguard; change R₁.count t≤1 at rfee
    have leftOld : Below (t+1) (dict P₁ L' (t::(D'++R₁))) := by
      intro v m; simp only [dict,List.mem_append,List.mem_reverse,List.mem_cons] at m
      rcases m with (hp|hl)|rfl|(hd|hr); exact pNew v hp; exact lNew v hl; omega; exact dNew v hd; exact rNew v hr
    have leftGuard : Guarded (t::(D'++R₁)) := by
      intro v m; rcases List.mem_append.mp m with hd|hr; have := dNew v hd; omega; have := rNew v hr; omega
    obtain ⟨P₂,R₂,lh⟩ := ih (t+1) P₁ L' (t::(D'++R₁)) llen leftOld leftGuard
    obtain ⟨y,r₂⟩ : ∃y,R₂=y::(D'++R₁) := by cases lh.tail with | guarded a b tail => exact ⟨_,rfl⟩
    subst R₂
    let t' := t+1+(l.size:Int)
    have rightOld : Below t' (dict (y::P₂) D' R₁) := by
      simpa [dict,List.append_assoc,t'] using lh.fresh
    obtain ⟨P₃,R₃,rh⟩ := jh t' (y::P₂) D' R₁ dlen rightOld rguard
    have len2 : (y::P₂).length=P.length+l.size+1 := by simp [lh.prefixLength,plen]
    have tnext : t'+(r.size:Int) = t+((Tree.node l s dir r).size:Int) := by simp [t',Tree.size]; omega
    have ordinary := ordinary_row t P L x D R
    change _=dict P₁ L' (t::(D'++R₁)) at ordinary
    rw [ln] at ordinary
    have second := lh.state
    rw [plen] at second
    change _=P₂.reverse++y::(D'++R₁) at second
    have record : P₂.reverse++y::(D'++R₁)=dict (y::P₂) D' R₁ := by simp [dict,List.append_assoc]
    rw [record] at second
    have traverse : advance t (dict P (L++x::D) R) ((Tree.node l s dir r).preorder P.length)=P₃.reverse++R₃ := by
      simp only [Tree.preorder,advance,ordinary,advance_append,Tree.preorder_length,second,←len2]
      exact rh.state
    have sums : searchCost t (dict P (L++x::D) R) ((Tree.node l s dir r).preorder P.length)=
        (1+L'.count t+D'.count t)+P₁.count t+R₁.count t+
        searchCost (t+1) (dict P₁ L' (t::(D'++R₁))) (l.preorder P₁.length)+
        searchCost t' (dict (y::P₂) D' R₁) (r.preorder (y::P₂).length) := by
      simp only [Tree.preorder, searchCost,price_append,ordinary,Tree.preorder_length,second,len2,plen]
      have m := ordinary_row_price t P L x D R
      rw [ln,ordinary] at m
      change _=1+L'.count t+D'.count t+P₁.count t+R₁.count t at m
      rw [m]; dsimp [t']; omega
    have splits : ((Tree.node l s dir r).label t).cost (L++x::D)=
        1+L'.count t+D'.count t+(l.label (t+1)).cost L'+(r.label t').cost D' := by
      change (Tree.node (l.label (t+1)) t dir (r.label t')).cost _=_
      rw [Tree.cost_split _ _ _ _ _ _ _ (by simpa using ln)]; rfl
    refine ⟨P₃,R₃,⟨traverse,?_,rtail.trans rh.tail,rh.guard,?_,?_,?_⟩⟩
    · rw [rh.prefixLength,len2]; simp [Tree.size]; omega
    · rw [←tnext]; exact rh.fresh
    · rw [sums,splits]; have := lh.included; have := rh.included; omega
    · rw [sums,splits]
      have lp := lh.charged
      have rp := rh.charged
      have source := DequeBlocks.left_cons y P₂
      have lpref := DequeBlocks.left_scan_pay t (L.reverse.foldl max x) P pOld
      change P₁.count t+DequeBlocks.leftSize P₁≤DequeBlocks.leftSize P+1 at lpref
      simp only [Tree.size]; omega

end DequeSplit
