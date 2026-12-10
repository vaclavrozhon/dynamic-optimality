import Geometry.LookProgram

/-! Leave space for a whole birth gadget below each fresh integer stamp.
Multiplying all heights and true thresholds by the same positive factor
preserves individual strict records and all costs, including ties. -/
namespace DequeLooks
open DequeHeights

def scaled (k : Int) (xs : List Int) := xs.map (fun x => k*x)
def scaleProgram (k : Int) (p : Program) : Program := p.map (fun a=>(k*a.1,a.2))

def Room (k : Int) (xs : List Int) : Program → Prop
  | [] => True
  | (s,a)::p => (∀x∈xs,x+k≤s) ∧ Room k (step s a xs) p

private theorem lt_scaled {k x y : Int} (positive : 0<k) : k*x<k*y ↔ x<y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp e) (Int.le_of_lt positive)
    omega
  · exact fun h=>Int.mul_lt_mul_of_pos_left h positive

private theorem scale_from {k : Int} (positive : 0<k) (s b : Int) (xs : List Int) :
    scanFrom (k*s) (k*b) (scaled k xs)=scaled k (scanFrom s b xs) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [scaled,List.map_cons,scanFrom,lt_scaled positive]
    by_cases lt : b<x
    · simpa [lt,scaled] using congrArg (List.cons (k*s)) (ih x)
    · simpa [lt,scaled] using congrArg (List.cons (k*x)) (ih b)

private theorem scale_scan {k : Int} (positive : 0<k) (s : Int) (xs : List Int) :
    scan (k*s) (scaled k xs)=scaled k (scan s xs) := by
  cases xs with
  | nil => rfl
  | cons x xs => simpa [scaled,scan] using congrArg (List.cons (k*s)) (scale_from positive s x xs)

private theorem scale_reverse (k : Int) (xs : List Int) : (scaled k xs).reverse=scaled k xs.reverse := by simp [scaled]
private theorem scale_tail (k : Int) (xs : List Int) : (scaled k xs).tail=scaled k xs.tail := by cases xs <;> rfl

theorem scale_step {k : Int} (positive : 0<k) (t : Int) (a : Action) (xs : List Int) :
    step (k*t) a (scaled k xs)=scaled k (step t a xs) := by
  cases a <;> simp only [step,scale_scan positive,scale_reverse,scale_tail]
  · rfl
  · simp [scaled]

private theorem count_scale {k : Int} (positive : 0<k) (t : Int) (xs : List Int) :
    (scaled k xs).count (k*t)=xs.count t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : k*x=k*t ↔ x=t := by
      constructor
      · intro same
        rcases Int.lt_trichotomy x t with lt|same'|gt
        · have := (lt_scaled positive).mpr lt; omega
        · exact same'
        · have := (lt_scaled positive).mpr gt; omega
      · rintro rfl; rfl
    by_cases yes : x=t
    · subst x; simpa [scaled] using ih
    · simp [scaled,yes,show k*x≠k*t from fun h=>yes (eq.mp h)] at ih ⊢
      exact ih

theorem scale_price {k : Int} (positive : 0<k) (t : Int) (a : Action) (xs : List Int) :
    price (k*t) a (scaled k xs)=price t a xs := by
  cases a <;> simp only [price,scale_scan positive,scale_reverse,count_scale positive]

theorem scale_cost {k : Int} (positive : 0<k) (xs : List Int) (p : Program) :
    Cost (scaled k xs) (scaleProgram k p)=Cost xs p := by
  induction p generalizing xs with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨t,a⟩ := row
    change price _ _ _ + Cost (step _ _ _) (scaleProgram k rest)=_
    rw [scale_price positive,scale_step positive,ih]; rfl

theorem scale_room {k : Int} (positive : 0<k) (xs : List Int) (p : Program) (valid : Valid xs p) :
    Room k (scaled k xs) (scaleProgram k p) := by
  induction p generalizing xs with
  | nil => trivial
  | cons row rest ih =>
    obtain ⟨t,a⟩ := row
    refine ⟨?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      have le : u+1≤t := valid.1 u hu
      have eq := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt positive)
      simpa [Int.mul_add] using eq
    · change Room k (step (k*t) a (scaled k xs)) (scaleProgram k rest)
      rw [scale_step positive]; exact ih _ valid.2.2

end DequeLooks
