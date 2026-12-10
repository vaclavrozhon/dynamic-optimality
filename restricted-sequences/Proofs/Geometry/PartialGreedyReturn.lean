import Geometry.PreorderRow
import Geometry.TraversalRetainedSupport

/-! A port of the fine dictionary contains real search keys, none
requested in the current word. Its whole settled interval enters the
lower prefix without any access. -/
namespace DequeSplit.Fringe.Cut
open DequeHeights DequePathSearch DequeSplit
noncomputable section

def requests : Cut → Nat → List Nat
  | .empty,_ | .port ..,_ => []
  | .node l _ _ r,b => (b+l.fine.size)::(l.requests b++r.requests (b+l.fine.size+1))

@[simp] theorem requests_length (F : Cut) (b : Nat) : (F.requests b).length=F.high.size := by
  induction F generalizing b <;> simp_all [requests,high,Tree.size] <;> omega

theorem requests_range (F : Cut) (b : Nat) : ∀i∈F.requests b,b≤i ∧ i<b+F.fine.size := by
  induction F generalizing b with
  | empty | port => simp [requests]
  | node l s d r ih jh =>
    intro i im; simp only [requests,List.mem_cons,List.mem_append] at im
    simp only [fine,Tree.size]
    rcases im with rfl|le|ri
    · omega
    · have := ih b i le;omega
    · have := jh (b+l.fine.size+1) i ri;omega

def work : Cut → Int → List Int → Nat
  | .empty,_,_ | .port ..,_,_ => 0
  | .node l _ _ r,t,xs =>
    let m:=l.fine.size
    let x:=(xs.drop m).headD 0
    let L:=scanBack t x (xs.take m)
    let R:=scanFrom t x (xs.drop (m+1))
    1+L.count t+R.count t+l.work (t+1) L+r.work (t+1+l.high.size) R

theorem work_split (l r : Cut) (s : Int) (d : Bool) (t : Int) (L R : List Int) (x : Int)
    (dim : L.length=l.fine.size) :
    (node l s d r).work t (L++x::R) =
      1+(scanBack t x L).count t+(scanFrom t x R).count t+
      l.work (t+1) (scanBack t x L)+r.work (t+1+l.high.size) (scanFrom t x R) := by
  simp [work,←dim]

structure PartialReturn (F : Cut) (t : Int) (P A R : List Int) (P' R' : List Int) : Prop where
  state : advance t (dict P A R) (F.requests P.length)=P'.reverse++R'
  prefixLength : P'.length=P.length+F.fine.size
  tail : SameTail R R'
  guard : Guarded R'
  fresh : Below (t+F.high.size) (P'.reverse++R')
  included : F.work t A≤searchCost t (dict P A R) (F.requests P.length)
  charged : searchCost t (dict P A R) (F.requests P.length)+DequeBlocks.leftSize P' ≤
    F.work t A+DequeBlocks.leftSize P+2*F.high.size+F.fine.size

theorem left_append (a p : List Int) : DequeBlocks.leftSize (a++p)≤a.length+DequeBlocks.leftSize p := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    have h:=DequeBlocks.left_cons x (xs++p)
    simp only [List.cons_append,List.length_cons];omega

theorem passive_return (F : Cut) (noop : ∀b,F.requests b=[]) (none : F.high.size=0)
    (free : ∀t xs,F.work t xs=0) (t : Int) (P A R : List Int) (dim : A.length=F.fine.size)
    (old : Below t (dict P A R)) (guard : Guarded R) : PartialReturn F t P A R (A.reverse++P) R := by
  have eq : (A.reverse++P).reverse++R=dict P A R := by simp [dict]
  refine ⟨by simp [noop,advance,dict],by simp [dim,Nat.add_comm],.refl R,guard,?_,?_,?_⟩
  · simpa [none,dict] using old
  · simp [free]
  · have h:=left_append A.reverse P
    simpa [noop,searchCost,free,none,Nat.add_comm,dim] using h

set_option maxHeartbeats 1000000 in
theorem partial_return (F : Cut) (t : Int) (P A R : List Int) (n : A.length=F.fine.size)
    (old : Below t (dict P A R)) (upperGuard : Guarded R) :
    ∃P' R',PartialReturn F t P A R P' R' := by
  induction F generalizing t P A R with
  | empty | port =>
    exact ⟨_,_,passive_return _ (fun _=>rfl) rfl (fun _ _=>rfl) _ _ _ _ n old upperGuard⟩
  | node l s dir r ih jh =>
    obtain ⟨L,x,D,rfl,ln,rn⟩ := split_exists l.fine.size r.fine.size A n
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
    have llen : L'.length=l.fine.size := by simp [L',scanBack,ln]
    have dlen : D'.length=r.fine.size := by simp [D',rn]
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
    let t' := t+1+(l.high.size:Int)
    have rightOld : Below t' (dict (y::P₂) D' R₁) := by
      simpa [dict,List.append_assoc,t'] using lh.fresh
    obtain ⟨P₃,R₃,rh⟩ := jh t' (y::P₂) D' R₁ dlen rightOld rguard
    have len2 : (y::P₂).length=P.length+l.fine.size+1 := by simp [lh.prefixLength,plen]
    have tnext : t'+(r.high.size:Int) = t+((node l s dir r).high.size:Int) := by simp [t',high,Tree.size]; omega
    have ordinary := ordinary_row t P L x D R
    change _=dict P₁ L' (t::(D'++R₁)) at ordinary
    rw [ln] at ordinary
    have second := lh.state
    rw [plen] at second
    change _=P₂.reverse++y::(D'++R₁) at second
    have record : P₂.reverse++y::(D'++R₁)=dict (y::P₂) D' R₁ := by simp [dict,List.append_assoc]
    rw [record] at second
    have traverse : advance t (dict P (L++x::D) R) ((node l s dir r).requests P.length)=P₃.reverse++R₃ := by
      simp only [requests,advance,ordinary,advance_append,requests_length,second,←len2]
      exact rh.state
    have sums : searchCost t (dict P (L++x::D) R) ((node l s dir r).requests P.length)=
        (1+L'.count t+D'.count t)+P₁.count t+R₁.count t+
        searchCost (t+1) (dict P₁ L' (t::(D'++R₁))) (l.requests P₁.length)+
        searchCost t' (dict (y::P₂) D' R₁) (r.requests (y::P₂).length) := by
      simp only [requests, searchCost,price_append,ordinary,requests_length,second,len2,plen]
      have m := ordinary_row_price t P L x D R
      rw [ln,ordinary] at m
      change _=1+L'.count t+D'.count t+P₁.count t+R₁.count t at m
      rw [m]; dsimp [t']; omega
    have splits : (node l s dir r).work t (L++x::D)=
        1+L'.count t+D'.count t+l.work (t+1) L'+r.work t' D' :=
      work_split l r s dir t L D x ln
    refine ⟨P₃,R₃,⟨traverse,?_,rtail.trans rh.tail,rh.guard,?_,?_,?_⟩⟩
    · rw [rh.prefixLength,len2]; simp [fine,high,Tree.size]; omega
    · rw [←tnext]; exact rh.fresh
    · rw [sums,splits]; have := lh.included; have := rh.included; omega
    · rw [sums,splits]
      have lp := lh.charged
      have rp := rh.charged
      have source := DequeBlocks.left_cons y P₂
      have lpref := DequeBlocks.left_scan_pay t (L.reverse.foldl max x) P pOld
      change P₁.count t+DequeBlocks.leftSize P₁≤DequeBlocks.leftSize P+1 at lpref
      simp only [fine,high,Tree.size]; omega

#print axioms partial_return
end
end DequeSplit.Fringe.Cut
