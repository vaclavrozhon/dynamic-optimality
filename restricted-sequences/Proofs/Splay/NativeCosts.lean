import Splay.NativeTrace
import Splay.CompilerCost

/-! Chronological relabeling preserves the actual rotation-pair count on
every native pop, hence on any selected set of source rows and globally. -/
namespace DequeSplay.DeathClock
open Forest

theorem lift_pairs {w : List Op} (run : NativeRun .nil w .nil) (i : Nat) :
    ((lift run).pairs i).length=(nativeOp w i).nativePairs (state .nil w i) := by
  unfold Trace.pairs Op.nativePairs
  change (match (nativeOp w i).rename _, ((encode (state .nil w i)).rename _) with
    | .pop _,.cons _ _ r=>r.links | _,_=>[]).length=_
  cases hop : nativeOp w i <;> cases htree : encode (state .nil w i) <;>
    simp [Op.rename,rename]

theorem native_cost_sum (s : Tree) (w : List Op) :
    ((List.range w.length).map (fun i=>(nativeOp w i).nativePairs (state s w i))).sum=
    nativeCost s w := by
  induction w generalizing s with
  | nil => simp [nativeCost]
  | cons a w ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,nativeCost]
    change a.nativePairs s + ((List.range w.length).map
      (fun i=>(nativeOp w i).nativePairs (state (s.applyOp a) w i))).sum=_
    rw [ih]

theorem lift_cost {w : List Op} (run : NativeRun .nil w .nil) : (lift run).cost=nativeCost .nil w := by
  unfold Trace.cost
  simp only [lift_length,lift_pairs]
  exact native_cost_sum _ _

theorem lift_selected {w : List Op} (run : NativeRun .nil w .nil) (rows : List Nat) :
    (rows.map (fun i=>((lift run).pairs i).length)).sum=
    (rows.map (fun i=>(nativeOp w i).nativePairs (state .nil w i))).sum := by
  simp only [lift_pairs]

end DequeSplay.DeathClock

