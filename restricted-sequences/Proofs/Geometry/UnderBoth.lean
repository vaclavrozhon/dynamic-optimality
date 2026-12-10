import Geometry.UnderPrepared

/-! A static array with a prescribed sequence of left/right deletions.
The Bool is true for a right deletion. The specified cutoff is capped by
the old height of the corresponding removed endpoint. -/
namespace DequeUnderBoth
open DequeUnder

abbrev Program := List (Int × Bool × Int)

def step (s : Int) (right : Bool) (cut : Int) (xs : List Int) : List Int :=
  if right then (DequeUnderAbs.step s (.near cut) xs.reverse).reverse
  else DequeUnderAbs.step s (.near cut) xs

def price (s : Int) (right : Bool) (cut : Int) (xs : List Int) : Nat :=
  if right then DequeUnderAbs.price s (.near cut) xs.reverse
  else DequeUnderAbs.price s (.near cut) xs

def cost (xs : List Int) : Program → Nat
  | [] => 0
  | (s,right,cut)::p => price s right cut xs + cost (step s right cut xs) p

def Legal (xs : List Int) : Program → Prop
  | [] => True
  | (s,right,cut)::p => DequeEquiv.Fresh s xs ∧ xs≠[] ∧ Legal (step s right cut xs) p

end DequeUnderBoth

namespace DequeUnderBoth
open DequeUnder DequeEquiv DequeHeights

private def demand (side : Bool) : Program → Nat
  | [] => 0
  | (_,dir,_)::p => (if dir=side then 1 else 0)+demand side p

private theorem demand_sum (p : Program) : demand false p+demand true p=p.length := by
  induction p with
  | nil => rfl
  | cons row p ih =>
    obtain ⟨s,b,k⟩ := row
    cases b <;> simp [demand] <;> omega

private def frontier (b : Int) : List Int → Int
  | [] => b
  | y::ys => frontier (max b y) ys

private theorem scan_split (s b : Int) (xs ys : List Int) : scanFrom s b (xs++ys) =
    scanFrom s b xs ++ scanFrom s (frontier b xs) ys := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    by_cases hit : b<a
    · simp [scanFrom,frontier,hit,Int.max_eq_right (Int.le_of_lt hit),ih]
    · simp [scanFrom,frontier,hit,Int.max_eq_left (Int.not_lt.mp hit),ih]

private def beyond (cut : Int) (xs : List Int) := frontier (min cut (xs.headD 0)) xs.tail

private def leftOp (isRight : Bool) (k : Int) (r : List Int) : Command :=
  if isRight then .far (beyond k r) else .near k

private def rightOp (isRight : Bool) (k : Int) (l : List Int) : Command :=
  if isRight then .near k else .far (beyond k l)

private theorem physicalRow (s : Int) (dir : Bool) (k : Int) (l r : List Int)
    (ll : dir=false→l≠[]) (rr : dir=true→r≠[]) :
    step s dir k (l++r.reverse) = DequeUnderAbs.step s (leftOp dir k r) l ++
      (DequeUnderAbs.step s (rightOp dir k l) r).reverse ∧
    price s dir k (l++r.reverse) = DequeUnderAbs.price s (leftOp dir k r) l +
      DequeUnderAbs.price s (rightOp dir k l) r := by
  cases dir with
  | false =>
    cases l with
    | nil => exact False.elim (ll rfl rfl)
    | cons a l =>
      simp [step,price,DequeUnderAbs.step,DequeUnderAbs.price,leftOp,rightOp,beyond,scan_split,
        List.count_append,Nat.add_assoc]
  | true =>
    cases r with
    | nil => exact False.elim (rr rfl rfl)
    | cons b r =>
      simp [step,price,DequeUnderAbs.step,DequeUnderAbs.price,leftOp,rightOp,beyond,scan_split,
        List.count_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem fresh_members {s : Int} {xs : List Int} :
    DequeEquiv.Fresh s xs ↔ ∀v∈xs,v<s := by
  constructor
  · intro h v hv
    obtain ⟨i,lt,e⟩ := List.getElem_of_mem hv
    have high := h i lt
    simpa [atHeight,List.getElem?_eq_getElem lt,e] using high
  · intro h i hi
    simpa [atHeight,List.getElem?_eq_getElem hi] using h _ (List.getElem_mem hi)

private theorem split_arms (p : Program) (l r : List Int)
    (ll : demand false p≤l.length) (rr : demand true p≤r.length) (legal : Legal (l++r.reverse) p) :
    ∃ a b : DequeUnderAbs.Program, a.length=p.length ∧ b.length=p.length ∧
      DequeUnderAbs.Legal l a ∧ DequeUnderAbs.Legal r b ∧
      cost (l++r.reverse) p=DequeUnderAbs.Cost l a+DequeUnderAbs.Cost r b := by
  induction p generalizing l r with
  | nil => exact ⟨[],[],rfl,rfl,trivial,trivial,rfl⟩
  | cons row p ih =>
    obtain ⟨s,dir,k⟩ := row
    have ln : dir=false→l≠[] := by
      rintro rfl e; simp [demand,e] at ll
    have rn : dir=true→r≠[] := by
      rintro rfl e; simp [demand,e] at rr
    obtain ⟨state,fee⟩ := physicalRow s dir k l r ln rn
    let cl := leftOp dir k r
    let cr := rightOp dir k l
    let ll' := DequeUnderAbs.step s cl l
    let rr' := DequeUnderAbs.step s cr r
    have leftD : demand false p≤ll'.length := by
      cases dir <;> simp [demand] at ll <;> simp [ll',cl,leftOp,DequeUnderAbs.step] <;> omega
    have rightD : demand true p≤rr'.length := by
      cases dir <;> simp [demand] at rr <;> simp [rr',cr,rightOp,DequeUnderAbs.step] <;> omega
    have fresh := fresh_members.mp legal.1
    have leftF : DequeEquiv.Fresh s l := fresh_members.mpr (fun v m=>fresh v (List.mem_append_left _ m))
    have rightF : DequeEquiv.Fresh s r := fresh_members.mpr
      (fun v m=>fresh v (List.mem_append_right _ (List.mem_reverse.mpr m)))
    have rem := legal.2.2
    rw [state] at rem
    obtain ⟨a,b,la,lb,va,vb,pay⟩ := ih ll' rr' leftD rightD rem
    have leftN : ∀ c, cl=.near c→l≠[] := by cases dir <;> simp [cl,leftOp,ln]
    have rightN : ∀ c, cr=.near c→r≠[] := by cases dir <;> simp [cr,rightOp,rn]
    have pL : cl≠.push := by cases dir <;> simp [cl,leftOp]
    have pR : cr≠.push := by cases dir <;> simp [cr,rightOp]
    refine ⟨(s,cl)::a,(s,cr)::b,by simp [la],by simp [lb],
      ⟨leftF,leftN,pL,va⟩,⟨rightF,rightN,pR,vb⟩,?_⟩
    change price s dir k (l++r.reverse) + cost (step s dir k (l++r.reverse)) p = _
    rw [fee,state]
    change _ + cost (ll'++rr'.reverse) p =
      (DequeUnderAbs.price s cl l+DequeUnderAbs.Cost ll' a)+(DequeUnderAbs.price s cr r+DequeUnderAbs.Cost rr' b)
    rw [pay]
    dsimp only [cl,cr]
    omega

def coefficient : Nat := 4*(Arm.scanCoefficient+1)

/-- Every legal prefix with two-ended under-threshold deletions has linear
cost from its prescribed signed profile. The initial gap is chosen by
the exact number of remaining left requests; any unused keys stay on the right. -/
theorem prefix_linear (xs : List Int) (p : Program) (h : Legal xs p) (enough : p.length≤xs.length) :
    cost xs p ≤ coefficient*(xs.length+p.length) := by
  let k := demand false p
  let l := xs.take k
  let r := (xs.drop k).reverse
  have sizes := demand_sum p
  have limit : k≤xs.length := by dsimp [k]; omega
  have lsize : l.length=k := by simp [l,Nat.min_eq_left limit]
  have rsize : r.length=xs.length-k := by simp [r]
  have orig : l++r.reverse=xs := by simp [l,r]
  obtain ⟨a,b,la,lb,va,vb,pay⟩ := split_arms p l r (by change k≤_; omega)
    (by dsimp [k] at rsize; omega) (orig ▸ h)
  have paidL := DequeUnderAbs.arbitrary_cost l a va
  have paidR := DequeUnderAbs.arbitrary_cost r b vb
  have totalSize : l.length+r.length=xs.length := by omega
  have budget : 4*l.length+a.length+(4*r.length+b.length)≤4*(xs.length+p.length) := by omega
  have billed := Nat.mul_le_mul_left (Arm.scanCoefficient+1) budget
  rw [orig] at pay
  rw [Nat.mul_add] at billed
  change cost xs p≤(4*(Arm.scanCoefficient+1))*(xs.length+p.length)
  rw [Nat.mul_comm 4 (Arm.scanCoefficient+1),Nat.mul_assoc]
  omega

theorem cost_linear (xs : List Int) (p : Program) (h : Legal xs p) (n : p.length=xs.length) :
    cost xs p ≤ coefficient*(xs.length+p.length) := prefix_linear xs p h (Nat.le_of_eq n)

end DequeUnderBoth
