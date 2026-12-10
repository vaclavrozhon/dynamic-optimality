import Geometry.TraversalRayReplay
import Geometry.TraversalForkRows
namespace DequeTraversal.Trace
open DequeHeights DequeSplit
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

theorem range_join (b l r : Nat) :
    List.range' b l ++ List.range' (b+l) r=List.range' b (l+r) := by
  exact (by simpa only [Nat.one_mul] using (List.range'_append (s:=b) (m:=l) (n:=r) (step:=1)))

theorem range_split (t l r : Nat) :
    List.range' t (l+1+r)=t::(List.range' (t+1) l++List.range' (t+1+l) r) := by
  rw [range_join]; have eq : l+1+r=(l+r)+1 := by omega
  rw [eq,List.range'_succ]

theorem window_cons (t b k : Nat) : A.window t b (k+1)=A.before t b::A.window t (b+1) k := by
  rw [window,List.ofFn_succ]
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,window]
  congr 1; apply congrArg List.ofFn; funext x
  congr 1; omega

theorem stamped_iff {t y} : A.before (t+1) y=stamp t ↔ A.Hit t y := by
  constructor
  · intro eq; by_cases h : A.Hit t y
    · exact h
    · have cold := A.before_le_stamp t y; rw [A.no_update h] at eq; omega
  · exact A.stamp_of_hit

theorem marks_window (t b k : Nat) :
    marks (stamp t) b (A.window (t+1) b k)=
    (List.range' b k).filter (fun y=>decide (A.Hit t y)) := by
  induction k generalizing b with
  | zero => simp [window,marks]
  | succ k ih =>
    rw [A.window_cons,List.range'_succ]
    by_cases h : A.Hit t b <;> simp [marks,A.stamped_iff,h,ih]

theorem marks_component {t b k} (C : A.Component t b k) (xl : b≤A.src t)
    (xr : A.src t<b+k) :
    marks (stamp t) b (A.window (t+1) b k)=A.touchedRanks t := by
  have bounds := C.bounds
  have restrict (y:Nat) (h:A.Hit t y) := (A.component_reach C xl xr).mp (A.hit_reach h)
  have emptyLeft : (List.range' 0 b).filter (fun y=>decide (A.Hit t y))=[] := by
    rw [List.filter_eq_nil_iff]; intro y m; simp only [decide_eq_true_eq]
    obtain ⟨i,ib,eq⟩ := List.mem_range'.mp m
    intro h; have := restrict y h; omega
  have emptyRight : (List.range' (b+k) (n-(b+k))).filter (fun y=>decide (A.Hit t y))=[] := by
    rw [List.filter_eq_nil_iff]; intro y m; simp only [decide_eq_true_eq]
    obtain ⟨i,ib,eq⟩ := List.mem_range'.mp m
    intro h; have := restrict y h; omega
  have ranges : List.range n = List.range' 0 b ++ List.range' b k ++ List.range' (b+k) (n-(b+k)) := by
    rw [List.range_eq_range']
    have first := range_join 0 b k
    have both := range_join 0 (b+k) (n-(b+k))
    simp only [Nat.zero_add] at first both
    rw [first,both]; congr 1; omega
  rw [A.marks_window,touchedRanks,ranges,List.filter_append,List.filter_append,emptyLeft,emptyRight]
  simp

theorem component_fork {t b l r} (C : A.Component t b (l+1+r)) (piv : A.src t=b+l) :
    (¬A.MinRow t ∧ ¬A.MaxRow t) ↔ (0<l ∧ 0<r) := by
  have bounds (y : Nat) := A.component_reach (y:=y) C (x:=A.src t) (by omega) (by omega)
  constructor
  · rintro ⟨noL,noR⟩
    constructor
    · by_cases zz : l=0
      · exact False.elim (noL (fun y hy => by have := (bounds y).mp hy; omega))
      · omega
    · by_cases zz : r=0
      · exact False.elim (noR (fun y hy => by have := (bounds y).mp hy; omega))
      · omega
  · rintro ⟨hl,hr⟩
    constructor
    · intro min; have := min b ((bounds _).mpr (by omega)); omega
    · intro max; have := max (b+l+1) ((bounds _).mpr (by omega)); omega

end
end DequeTraversal.Trace
