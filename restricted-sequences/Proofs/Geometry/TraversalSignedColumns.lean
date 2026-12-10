import Geometry.TraversalSignedTrace
import Audits.TraversalSignedGrid

/-! Chronological successors reindex injectively inside each physical target
column. Expressing the real rays as this same rectangular sum makes the
signed row telescope applicable to any independently lowered execution. -/
namespace DequeTraversal.Trace
open Classical DequeSignedRows
noncomputable section
variable {n : Nat} (A : Trace n)

def activeDates (y : Nat) := (List.range n).filter (fun t=>decide (A.RayCell t y))
def layerSite (h : Nat→Nat) (j t y : Nat) := cutLevel j (A.raySite h t y)
def layerRay (h : Nat→Nat) (j : Nat) (d : Bool) (t : Nat) := (A.trueRay d t).map (A.layerSite h j t)
def table (h : Nat→Nat) (j : Nat) := (List.range n).flatMap (fun t=>[A.layerRay h j false t,A.layerRay h j true t])

private theorem int_sum_congr {α : Type} (xs : List α) (f g : α→Int) (h : ∀x∈xs,f x=g x) :
    total xs f=total xs g := by simp [total,List.map_congr_left h]

private theorem int_sum_map {α β : Type} (xs : List α) (f : α→β) (g : β→Int) :
    total (xs.map f) g=total xs (fun x=>g (f x)) := by simp [total,List.map_map,Function.comp_def]

private theorem int_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α→β→Int) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons b bs ih => simpa [total] using ih
  | cons x xs ih =>
    change total ys (f x)+total xs (fun z=>total ys (f z))=total ys (fun y=>f x y+total xs (fun z=>f z y))
    rw [sum_add,ih]

private theorem int_sum_filter {α : Type} (xs : List α) (p : α→Bool) (f : α→Int) :
    total (xs.filter p) f=total xs (fun x=>if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h:p x <;> simp [total,h] at ih ⊢ <;> omega

@[simp] theorem mem_activeDates {t y} : t∈A.activeDates y ↔ A.RayCell t y := by
  simp only [activeDates,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨A.hit_time h.1,h⟩⟩

private theorem ray_partition (t y : Nat) :
    (A.RayHit false t y ∨ A.RayHit true t y) ↔ A.RayCell t y := by
  constructor
  · rintro (h|h) <;> exact (A.rayCell_spec h).1
  · intro h
    have a:=A.rayCell_side h
    cases e:A.actualSide t y with
    | false => exact Or.inl (e ▸ a)
    | true => exact Or.inr (e ▸ a)

private theorem int_sum_rays (t : Nat) (f : Nat→Int) :
    total (A.trueRay false t) f+total (A.trueRay true t) f =
      total (List.range n) (fun y=>if A.RayCell t y then f y else 0) := by
  unfold trueRay
  rw [int_sum_filter,int_sum_filter,←sum_add]
  apply int_sum_congr
  intro y _
  by_cases l : A.RayHit false t y
  · have side:=(A.rayCell_spec l).2
    have other : ¬A.RayHit true t y := fun q=>by have := (A.rayCell_spec q).2; simp_all
    simp [l,other,(A.rayCell_spec l).1]
  · by_cases r : A.RayHit true t y
    · simp [l,r,(A.rayCell_spec r).1]
    · have no : ¬A.RayCell t y:=fun cell=>((A.ray_partition t y).mpr cell).elim l r
      simp [l,r,no]

theorem table_column_sum (h : Nat→Nat) (j : Nat) (f : Site→Int) :
    cellsTotal (A.table h j) f =
      total (List.range n) (fun y=>total (A.activeDates y) (fun t=>f (A.layerSite h j t y))) := by
  have rowSum (ts : List Nat) :
      cellsTotal (ts.flatMap (fun t=>[A.layerRay h j false t,A.layerRay h j true t])) f =
        total ts (fun t=>total (List.range n) (fun y=>if A.RayCell t y then f (A.layerSite h j t y) else 0)) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      let g (v : Nat):=total (List.range n) (fun y=>if A.RayCell v y then f (A.layerSite h j v y) else 0)
      change total (A.layerRay h j false t) f+
        (total (A.layerRay h j true t) f+cellsTotal (ts.flatMap (fun v=>[A.layerRay h j false v,A.layerRay h j true v])) f)=g t+total ts g
      have pair : total (A.layerRay h j false t) f+total (A.layerRay h j true t) f=g t := by
        unfold layerRay; rw [int_sum_map,int_sum_map,A.int_sum_rays]
      rw [←Int.add_assoc,pair,ih]
  rw [table,rowSum,int_sum_swap]
  apply int_sum_congr
  intro y _
  simp [activeDates,int_sum_filter]

private def atLevel (j w : Nat) : Int := if j≤w then 1 else 0

private theorem int_count (xs : List Nat) (p : Nat→Bool) :
    total xs (fun x=>if p x then 1 else 0)=((xs.filter p).length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx:p x <;> simp [total,hx] at ih ⊢ <;> omega

theorem column_receipts (h : Nat→Nat) {j : Nat} (pos : 0<j) (y : Nat) :
    total (A.activeDates y) (fun t=>atLevel j (A.nextWeight h t y))≤
      total (A.activeDates y) (fun t=>atLevel j (A.oldWeight h t y)) := by
  let old:= (A.activeDates y).filter (fun t=>decide (j≤A.oldWeight h t y))
  let later:= (A.activeDates y).filter (fun t=>decide (j≤A.nextWeight h t y))
  let recv (t : Nat) := (A.laterDate t y).getD n
  have receipt (t) (mem:t∈later) :
      A.Previous t (recv t) y ∧ recv t∈old := by
    obtain ⟨cell,hi⟩:=List.mem_filter.mp mem
    have hi':=of_decide_eq_true hi
    cases dest:A.laterDate t y with
    | none => simp [nextWeight,dest] at hi';omega
    | some v =>
      obtain ⟨prev,real⟩:=(A.later_some (A.mem_activeDates.mp cell)).mp dest
      have yes : j≤A.oldWeight h v y:=by simpa [nextWeight,dest] using hi'
      have val : recv t=v := by simp [recv,dest]
      rw [val]
      exact ⟨prev,List.mem_filter.mpr ⟨A.mem_activeDates.mpr real,decide_eq_true yes⟩⟩
  have nd : later.Nodup := (List.nodup_range.filter _).filter _
  have mapped : (later.map recv).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro u v hu hv ne eq
    have pu:=(receipt u hu).1
    rw [eq] at pu
    exact ne (A.previous_unique pu (receipt v hv).1)))
  have sub : later.map recv⊆old := by
    intro v mem; obtain ⟨t,m,rfl⟩:=List.mem_map.mp mem;exact (receipt t m).2
  have len:=mapped.length_le_of_subset sub
  have convert (w : Nat→Nat) : total (A.activeDates y) (fun t=>atLevel j (w t))=
      (((A.activeDates y).filter (fun t=>decide (j≤w t))).length:Int) := by
    simpa [atLevel] using int_count (A.activeDates y) (fun t=>decide (j≤w t))
  rw [convert,convert]
  change (later.length:Int)≤(old.length:Int)
  simp only [List.length_map] at len;omega

theorem columns_budget (h : Nat→Nat) {j : Nat} (pos : 0<j) :
    cellsTotal (A.table h j) (fun y=>(y.later:Int))≤cellsTotal (A.table h j) (fun y=>(y.old:Int)) := by
  rw [A.table_column_sum,A.table_column_sum]
  apply int_le_sum
  intro y _
  have conv (w : Nat) : (↑(if j≤w then 1 else 0 : Nat):Int)=atLevel j w := by
    by_cases e:j≤w <;> simp [atLevel,e]
  have next : (fun t=>((A.layerSite h j t y).later:Int)) = (fun t=>atLevel j (A.nextWeight h t y)) :=
    funext (fun t=>conv (A.nextWeight h t y))
  have old : (fun t=>((A.layerSite h j t y).old:Int)) = (fun t=>atLevel j (A.oldWeight h t y)) :=
    funext (fun t=>conv (A.oldWeight h t y))
  rw [next,old]
  exact A.column_receipts h pos y

end
end DequeTraversal.Trace
