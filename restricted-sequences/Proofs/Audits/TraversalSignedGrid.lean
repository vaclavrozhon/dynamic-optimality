import Audits.TraversalSignedPeaks

/-! Finite accounting across true rays. At each level the omitted initial
entry of a target column yields the only discrepancy in reindexing its
chronological successors. -/
namespace DequeSignedRows
open Classical

def positive (e : Site×Site) := max (residual e) 0
def negative (e : Site×Site) := max (-residual e) 0
def outwardEndFee (xs : List Site) : Int := if ∃y∈xs,0<y.old then 2 else 0

def raysTotal (rays : List (List Site)) (f : Site×Site→Int) :=
  total rays (fun xs=>total (edges leftEnd rightEnd xs) f)
def cellsTotal (rays : List (List Site)) (f : Site→Int) := total rays (fun xs=>total xs f)
def discarded (xs : List Site) : Int := (badPairs false leftEnd (xs++[rightEnd])).length

theorem int_le_sum {α : Type} (xs : List α) (f g : α→Int) (point : ∀x∈xs,f x≤g x) :
    total xs f≤total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have v:=ih (fun y hy=>point y (List.mem_cons_of_mem _ hy))
    have h:=point x List.mem_cons_self
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

private theorem end_fee (xs : List Site) :
    debit (finished false leftEnd (xs++[rightEnd]))≤outwardEndFee xs := by
  by_cases pos : ∃y∈xs,0<y.old
  · cases finished false leftEnd (xs++[rightEnd]) <;> simp [debit,outwardEndFee,pos]
  · have zero : finished false leftEnd (xs++[rightEnd])=false := by
      by_cases v : finished false leftEnd (xs++[rightEnd])=true
      · obtain ⟨y,m,h⟩:=finish_needs_positive v
        simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
        rcases m with rfl|inX|rfl
        · contradiction
        · exact False.elim (pos ⟨y,inX,h⟩)
        · contradiction
      · exact Bool.eq_false_iff.mpr v
    simp [debit,outwardEndFee,zero,pos]

theorem one_ray (xs : List Site) (bits : ∀y∈xs,y.old≤1) :
    total (edges leftEnd rightEnd xs) positive ≤
      total (edges leftEnd rightEnd xs) negative+
      (total xs (fun x=>(x.later:Int))-total xs (fun x=>(x.old:Int)))+
      (discarded xs+discarded xs)+outwardEndFee xs := by
  have mass:=row_balance xs
  have down:=settle false leftEnd (xs++[rightEnd]) (by simp) (by
    intro y hy
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|hx|rfl
    · decide
    · exact bits y hx
    · decide)
  rw [steps_last] at down
  have split : residual=(fun e=>positive e-negative e) := by
    funext e; unfold positive negative; omega
  have sig : debit false=0:=rfl
  rw [split,sum_sub] at mass
  have endp:=end_fee xs
  unfold discarded
  omega

/-- The complete signed telescope at one height. The physical certificates
for each nonpositive turn and selected unbalanced junction are independent. -/
theorem grid_level (rays : List (List Site)) (bits : ∀xs∈rays,∀y∈xs,y.old≤1)
    (columns : cellsTotal rays (fun x=>(x.later:Int))≤cellsTotal rays (fun x=>(x.old:Int))) :
    raysTotal rays positive ≤ raysTotal rays negative +
      (total rays discarded+total rays discarded)+total rays outwardEndFee := by
  have each:=int_le_sum rays _ _ (fun xs hm=>one_ray xs (bits xs hm))
  rw [sum_add,sum_add,sum_add,sum_add,sum_sub] at each
  unfold raysTotal cellsTotal at *
  omega

/-- A site's choice points along one edge. Each inward edge owns two choices,
and an edge with agreeing arrows owns one. The end sites own none. -/
def ordinary (e : Site×Site) : Int := if e.1.rightward=e.2.rightward then 1 else 0
def inwardCount (e : Site×Site) : Int := if falling e.1 e.2 then 1 else 0

theorem owned_sites (xs : List Site) :
    (xs.length:Int) = total (edges leftEnd rightEnd xs) ordinary +
                       (total (edges leftEnd rightEnd xs) inwardCount + total (edges leftEnd rightEnd xs) inwardCount) := by
  let f (x : Site) : Int:=if x.rightward then 1 else 0
  let g (x : Site) : Int:=if x.rightward then 0 else 1
  have e : (fun p : Site×Site=>f p.1+g p.2)=
      (fun p=>ordinary p+(inwardCount p+inwardCount p)) := by
    funext p
    rcases p with ⟨⟨i,a,u,v⟩,⟨j,b,r,s⟩⟩
    cases a <;> cases b <;> rfl
  have counts : total xs (fun x=>f x+g x)=(xs.length:Int) := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      have single : f x+g x=1 := by cases k:x.rightward <;> simp [f,g,k]
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ] at *;omega
  have base:=flow_sum leftEnd rightEnd xs f g
  rw [e,sum_add,sum_add,counts] at base
  simpa [f,g,leftEnd,rightEnd] using base.symm

def cutLevel (j : Nat) (s : Site) : Site :=
  {s with old:=if j≤s.old then 1 else 0,later:=if j≤s.later then 1 else 0}

@[simp] theorem cutLevel_small (s : Site) (j : Nat) : (cutLevel j s).old≤1 := by
  simp only [cutLevel];split <;> decide

end DequeSignedRows
