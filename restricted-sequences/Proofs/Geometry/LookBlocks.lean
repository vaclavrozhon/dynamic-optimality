import Geometry.LookProgram
import Geometry.LookGadget

/-! Projection of genuine scans through ordered blocks of colder query keys.
Each block is written toward its own end as a run of reserved keys followed
by the real key. Only a query whose source owns the first block consumes one
reservation. -/
namespace DequeLooks
open DequeHeights
structure Block where
  val : Int
  low : Int
  qty : Nat
  deriving DecidableEq, Repr

def front (xs : List Block) := xs.flatMap (fun b=>List.replicate b.qty b.low++[b.val])
def back (xs : List Block) := xs.flatMap (fun b=>b.val::List.replicate b.qty b.low)
def vals (xs : List Block) := xs.map Block.val

def Good : List Block → Prop
  | [] => True
  | b::bs => b.low<b.val ∧ (∀z∈bs,z.low<b.val) ∧ Good bs

def layout (l r : List Block) := front l ++ (front r).reverse
def reals (l r : List Block) := vals l ++ (vals r).reverse

theorem layout_flip (l r : List Block) : (layout l r).reverse=layout r l := by simp [layout]
theorem reals_flip (l r : List Block) : (reals l r).reverse=reals r l := by simp [reals]

private theorem front_reverse (xs : List Block) : (front xs).reverse=back xs.reverse := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [front,back,List.flatMap_append] at ih ⊢; simp [ih]

private theorem vals_reverse (xs : List Block) : (vals xs).reverse=vals xs.reverse := by simp [vals]

theorem Good.self_low {bs : List Block} (ok : Good bs) : ∀b∈bs,b.low<b.val := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    intro b mem; rcases List.mem_cons.mp mem with rfl|h
    · exact ok.1
    · exact ih ok.2.2 b h

private theorem skips (s k d : Int) (q : Nat) (xs : List Int) (low : d≤k) :
    scanFrom s k (List.replicate q d++xs)=List.replicate q d++scanFrom s k xs := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ,scanFrom,show ¬k<d by omega,ih]

def paintedFrom (s k : Int) : List Block → List Block
  | [] => []
  | b::bs =>
    let h := if k<b.val then s else b.val
    {b with val:=h} :: paintedFrom s (max k b.val) bs

def through (k : Int) : List Block → Int
  | [] => k
  | b::bs => through (max k b.val) bs

private theorem front_scan (s k : Int) (bs : List Block) (tail : List Int)
    (low : ∀b∈bs,b.low≤k) :
    scanFrom s k (front bs++tail)=front (paintedFrom s k bs)++scanFrom s (through k bs) tail := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    have lb := low b List.mem_cons_self
    have rest : ∀z∈bs,z.low≤max k b.val :=
      fun z m=>Int.le_trans (low z (List.mem_cons_of_mem _ m)) (Int.le_max_left _ _)
    simp only [front,List.flatMap_cons,paintedFrom,through,List.append_assoc,List.singleton_append]
    rw [skips _ _ _ _ _ lb]
    have eq := ih (max k b.val) rest
    unfold front at eq
    by_cases hit : k<b.val
    · simp [hit,scanFrom,Int.max_eq_right (Int.le_of_lt hit)] at eq ⊢; exact eq
    · simp [hit,scanFrom,Int.max_eq_left (Int.not_lt.mp hit)] at eq ⊢; exact eq

private theorem back_scan (s k : Int) (bs : List Block) (valid : ∀b∈bs,b.low≤b.val) :
    scanFrom s k (back bs)=back (paintedFrom s k bs) := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    have lb := valid b List.mem_cons_self
    have eq := ih (max k b.val) (fun z m=>valid z (List.mem_cons_of_mem _ m))
    simp only [back,List.flatMap_cons,paintedFrom,List.cons_append]
    unfold back at eq
    by_cases hit : k<b.val
    · simp [hit,scanFrom,Int.max_eq_right (Int.le_of_lt hit),skips _ _ _ _ _ lb] at eq ⊢; exact eq
    · have le := Int.not_lt.mp hit
      simp [hit,scanFrom,Int.max_eq_left le,skips _ _ _ _ _ (Int.le_trans lb le)] at eq ⊢; exact eq

private theorem vals_scan (s k : Int) (bs : List Block) (ys : List Int) :
    scanFrom s k (vals bs++ys)=vals (paintedFrom s k bs)++scanFrom s (through k bs) ys := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    have eq := ih (max k b.val)
    by_cases hit : k<b.val
    · simpa [vals,paintedFrom,through,scanFrom,hit,Int.max_eq_right (Int.le_of_lt hit)] using
        congrArg (List.cons s) eq
    · simpa [vals,paintedFrom,through,scanFrom,hit,Int.max_eq_left (Int.not_lt.mp hit)] using
        congrArg (List.cons b.val) eq

/-- Once the serving source has supplied its old height as a cutoff, all
remaining physical marks project exactly on both sides of the gap. -/
theorem project_rest {l r : List Block} (s k : Int)
    (low : ∀b∈l,b.low≤k) (good : Good r) :
    let l' := paintedFrom s k l
    let r' := (paintedFrom s (through k l) r.reverse).reverse
    scanFrom s k (layout l r)=layout l' r' ∧
    scanFrom s k (reals l r)=reals l' r' := by
  dsimp only
  have rr : ∀b∈r.reverse,b.low≤b.val := fun b m=>Int.le_of_lt (good.self_low _ (List.mem_reverse.mp m))
  unfold layout reals
  constructor
  · rw [front_scan _ _ _ _ low,front_reverse r,back_scan _ _ _ rr,front_reverse,List.reverse_reverse]
  · rw [vals_scan,vals_reverse r,vals_reverse,List.reverse_reverse]
    have only := vals_scan s (through k l) r.reverse []
    simpa [scanFrom] using congrArg (List.append (vals (paintedFrom s k l))) only

inductive Lift : List Block → List Block → Prop
  | nil : Lift [] []
  | cons {a b xs ys} (height : a.val≤b.val) (low : a.low=b.low) (qty : a.qty=b.qty)
      (tail : Lift xs ys) : Lift (a::xs) (b::ys)

theorem Lift.lows {xs ys : List Block} (h : Lift xs ys) : xs.map Block.low=ys.map Block.low := by
  induction h <;> simp_all

theorem Lift.quotas {xs ys : List Block} (h : Lift xs ys) : xs.map Block.qty=ys.map Block.qty := by
  induction h <;> simp_all

private theorem Lift.append {xs ys u v : List Block} (h : Lift xs ys) (f : Lift u v) :
    Lift (xs++u) (ys++v) := by
  induction h with
  | nil => exact f
  | cons v l q _ ih => exact .cons v l q ih

theorem Lift.rev {xs ys : List Block} (h : Lift xs ys) : Lift xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons v l q _ ih => simpa using ih.append (.cons v l q .nil)

theorem Lift.good {xs ys : List Block} (h : Lift xs ys) (g : Good xs) : Good ys := by
  induction h with
  | nil => trivial
  | @cons a b xs ys height low qty tail ih =>
    refine ⟨by have := g.1; omega,?_,ih g.2.2⟩
    intro z inys
    have m : z.low∈xs.map Block.low := tail.lows ▸ List.mem_map.mpr ⟨z,inys,rfl⟩
    obtain ⟨w,wm,eq⟩ := List.mem_map.mp m
    have := g.2.1 w wm; omega

theorem painted_lift (s k : Int) (bs : List Block) (cap : ∀b∈bs,b.val≤s) :
    Lift bs (paintedFrom s k bs) := by
  induction bs generalizing k with
  | nil => exact .nil
  | cons b bs ih =>
    have hb := cap b List.mem_cons_self
    exact .cons (by dsimp only; split <;> omega) rfl rfl
      (ih _ (fun z m=>cap z (List.mem_cons_of_mem _ m)))

private theorem front_sub (xs : List Block) : (vals xs).Sublist (front xs) := by
  induction xs with
  | nil => exact .slnil
  | cons b bs ih =>
    apply (ih.cons_cons b.val).trans
    simp [front,List.append_assoc]

theorem real_sub (l r : List Block) : (reals l r).Sublist (layout l r) :=
  (front_sub l).append (front_sub r).reverse

theorem front_cap (xs : List Block) (s : Int) (good : Good xs) (old : ∀b∈xs,b.val<s) :
    ∀h∈front xs,h<s := by
  intro h hh
  obtain ⟨b,bm,mem⟩ := List.mem_flatMap.mp hh
  rcases List.mem_append.mp mem with low|real
  · obtain ⟨_,eq⟩ := List.mem_replicate.mp low
    have := good.self_low _ bm; have := old _ bm; omega
  · exact (List.mem_singleton.mp real) ▸ old b bm

end DequeLooks
