import Geometry.TraversalRowMarks
import Geometry.TraversalReindex
import Geometry.BranchBudget

/-! Row-for-row realization of the complete signed array split. The second
component counts true two-child splits on the same chronological execution. -/
namespace DequeTraversal.Trace
open DequeSplit
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

theorem replay (T : Tree) (C : Ceilings) (t b : Nat)
    (comp : A.Component t b T.size) (endtime : t+T.size≤n)
    (seq : A.Segment t (T.preorder b))
    (cuts : ∀v,v<n→A.leftCut v=C.left (A.src v) ∧ A.rightCut v=C.right (A.src v)) :
    (T.label (stamp t)).genRows C (A.window t b T.size) b=
      (List.range' t T.size).map A.touchedRanks ∧
    ((List.range' t T.size).filter (fun v=>decide (¬A.MinRow v ∧ ¬A.MaxRow v))).length=T.branchCount := by
  induction T generalizing t b with
  | nil => simp [Tree.label,Tree.genRows,Tree.size,Tree.branchCount]
  | node l s d r ih jh =>
    simp only [Tree.size] at comp endtime ⊢
    simp only [Tree.preorder] at seq
    have root := A.segment_head seq
    have tail := A.segment_tail seq
    have leftSeg := A.segment_left tail
    have rightSeg := A.segment_right tail
    rw [l.preorder_length] at rightSeg
    have tv : t<n := by omega
    have stay := A.after_right comp root
    have outside (v : Nat) (lo:t+1≤v) (hi:v<t+1+l.size) : A.src v<b+l.size+1 := by
      have vi : v-(t+1)<(l.preorder b).length := by rw [l.preorder_length]; omega
      have h := leftSeg (v-(t+1)) vi
      have eq : t+1+(v-(t+1))=v := by omega
      rw [eq] at h
      have := l.preorder_range b _ (List.getElem_mem vi)
      omega
    have rightC := A.component_skip stay (show t+1≤t+1+l.size by omega) outside
    have windowEq : A.window (t+1+l.size) (b+l.size+1) r.size=A.window (t+1) (b+l.size+1) r.size := by
      unfold window; apply congrArg List.ofFn; funext i
      exact A.component_height_skip stay (by omega) outside (by omega)
    obtain ⟨lr,lf⟩ := ih (t+1) b (A.after_left comp root) (by omega) leftSeg
    obtain ⟨rr,rf⟩ := jh (t+1+l.size) (b+l.size+1) rightC (by omega) rightSeg
    rw [windowEq] at rr
    have lo := A.scan_left comp tv root
    have ro := A.scan_right comp tv root
    have ce := cuts t tv
    rw [ce.1,root] at lo
    rw [ce.2,root] at ro
    have head := A.marks_component comp (by omega) (by omega)
    rw [A.window_split (t+1) b l.size r.size,←root,A.stamp_of_hit (A.hit_source tv)] at head
    rw [root] at head
    have ldate : stamp t+1=stamp (t+1) := by unfold stamp; omega
    have rdate : stamp t+1+(l.size:Int)=stamp (t+1+l.size) := by unfold stamp; omega
    have split := Tree.genRows_split (l.label (stamp t+1)) (r.label (stamp t+1+l.size)) (stamp t) d C
      (A.window t b l.size) (A.window t (b+l.size+1) r.size) (A.before t (b+l.size)) b (by simp)
    constructor
    · rw [A.window_split t b l.size r.size]
      simp only [Tree.label]
      rw [split]
      simp only [Tree.label_size,ldate]
      rw [lo,ro]
      rw [show stamp (t+1)+(l.size:Int)=stamp (t+1+l.size) by unfold stamp; omega,lr,rr,head,
        range_split,List.map_cons,List.map_append]
    · rw [range_split]
      have law := A.component_fork comp root
      by_cases fork : 0<l.size ∧ 0<r.size
      · rw [List.filter_cons_of_pos (p:=fun v=>decide (¬A.MinRow v ∧ ¬A.MaxRow v)) (a:=t) (show decide (¬A.MinRow t ∧ ¬A.MaxRow t)=true from decide_eq_true (law.mpr fork)),
          List.filter_append,List.length_cons,List.length_append,lf,rf,Tree.branchCount,ite_eq_left fork]
        omega
      · rw [List.filter_cons_of_neg (p:=fun v=>decide (¬A.MinRow v ∧ ¬A.MaxRow v)) (a:=t) (show ¬decide (¬A.MinRow t ∧ ¬A.MaxRow t)=true from
          fun h => fork (law.mp (of_decide_eq_true h))),List.filter_append,List.length_append,lf,rf,
          Tree.branchCount,ite_eq_right fork,Nat.zero_add]

theorem build_window (T : Tree) (C : Ceilings) (xs : List Int) (cold) (dim : xs.length=T.size) :
    (build T C xs cold).window 0 0 T.size=xs := by
  apply List.ext_getElem (by simpa using dim.symm)
  intro i hi hj
  simp [window,before,build,List.getElem?_eq_getElem hj]

/-- Exact realization for arbitrary original signed stamp dates and both
independent clipped ray thresholds, with canonical counting times in A. -/
theorem realize_schedule (T : Tree) (C : Ceilings) (xs : List Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs) :
    ∃ A : Trace T.size,
      A.Segment 0 (T.preorder 0) ∧ (List.range T.size).map A.touchedRanks=T.genRows C xs 0 ∧
      A.forkDates.length=T.branchCount := by
  obtain ⟨D,ys,yslen,cold,exactRows⟩ := T.reindex C xs dim ord fresh
  let A := build T D ys cold
  have h := A.replay T D 0 0 A.start_component (by omega) (build_segment T D ys cold)
      (by intro v hv; exact ⟨rfl,rfl⟩)
  have inital := build_window T D ys cold yslen
  have fee := h.1
  rw [show A.window 0 0 T.size=ys from inital,show stamp 0=1 by rfl,exactRows] at fee
  refine ⟨A,build_segment T D ys cold,?_,?_⟩
  · rw [List.range_eq_range']; exact fee.symm
  · simpa only [forkDates,List.range_eq_range'] using h.2

theorem realize (T : Tree) (C : Ceilings) (xs : List Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs) :
    ∃ A : Trace T.size,
      (List.range T.size).map A.touchedRanks=T.genRows C xs 0 ∧
      A.forkDates.length=T.branchCount := by
  obtain ⟨A,_,rows,forks⟩:=realize_schedule T C xs dim ord fresh
  exact ⟨A,rows,forks⟩

theorem realize_cost (T : Tree) (C : Ceilings) (xs : List Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs) :
    ∃ A : Trace T.size,
      A.degreeOfDates (List.range T.size)=T.genCost C xs 0 ∧ A.forkDates.length=T.branchCount := by
  obtain ⟨A,rows,nb⟩ := realize T C xs dim ord fresh
  refine ⟨A,?_,nb⟩
  rw [Tree.genCost,←rows,degreeOfDates,List.map_map]; rfl

end
end DequeTraversal.Trace
