import Splay.DeathClock

/-! One native Splay action transports to the exact clocked forest action
on the same row. A survivor keeps its identity when the suffix clock moves. -/
namespace DequeSplay
open Forest
namespace DeathClock

private theorem same_date {i : Nat} {op : Op} {w : List Op} {x : Nat}
    (e : op≠.pop x) : atDate i (op::w) x=atDate (i+1) w x := by
  simp only [atDate,next,if_neg e]; omega

private theorem min_shape {t : Tree} {x : Nat} (m : t.minKey=some x) :
    ∃K rest, encode t=cons x K rest ∧ encode t.pop=K++rest.pairOff := by
  have head := m
  rw [Tree.minKey_inorder,←encode_labels] at head
  cases es : encode t with
  | nil => simp [es,labels] at head
  | cons k K rest =>
    rw [es] at head
    have eq : k=x := Option.some.inj head
    subst k
    refine ⟨K,rest,rfl,?_⟩
    have same := tree_pop (encode t)
    rw [tree_encode,es] at same
    rw [←same,encode_tree]
    rfl

theorem native_step {s t : Tree} {op : Op} {w : List Op} (i : Nat)
    (step : NativeStep s op t) (o : s.Ordered) (ready : Ready t.inorder w) :
    Step i ((encode s).rename (atDate i (op::w))) (op.rename (atDate i (op::w)))
      ((encode t).rename (atDate (i+1) w)) := by
  cases step with
  | @push x t small =>
    have eq : atDate i (.push x::w)=atDate (i+1) w := funext (fun _=>same_date (by simp))
    rw [eq]
    simp only [encode,rename_append,nil_append,rename_one,Op.rename]
    have proper : i<atDate (i+1) w x := by unfold atDate; omega
    apply Step.push _ _ proper
    intro y mem
    have ord := ready.clock_order (i+1)
    simp only [Tree.inorder,List.nil_append,List.map_cons] at ord
    exact (List.pairwise_cons.mp ord).1 y (by simpa using mem)
  | @pushMax x t big =>
    have eq : atDate i (.pushMax x::w)=atDate (i+1) w := funext (fun _=>same_date (by simp))
    rw [eq]
    simp only [encode,rename_append,rename_one,Op.rename,rename]
    apply Step.pushMax _ _ (by unfold atDate; omega)
    intro y mem
    have ord := ready.clock_order (i+1)
    simp only [Tree.inorder,List.map_append,List.map_cons,List.map_nil] at ord
    exact (List.pairwise_append.mp ord).2.2 y (by simpa using mem) _ List.mem_cons_self
  | shift p y a b c =>
    have eq : atDate i (.shift y::w)=atDate (i+1) w := funext (fun _=>same_date (by simp))
    rw [eq]
    simp only [encode,rename_append,rename_one,Op.rename]
    apply Step.shift
  | @pop x t min =>
    obtain ⟨K,r,es,after⟩ := min_shape min
    have fx : atDate i (.pop x::w) x=i := by simp [atDate,next]
    have low := Tree.min_pop_inorder min
    unfold Tree.Ordered at o
    rw [low] at o
    have survivor := (List.pairwise_cons.mp o).1
    let f := atDate i (.pop x::w)
    have keep : (K++r.pairOff).rename (atDate (i+1) w)=(K++r.pairOff).rename f := by
      apply rename_congr
      intro y m
      rw [←after,encode_labels] at m
      exact (same_date (by simp [Nat.ne_of_lt (survivor y m)] : Op.pop x≠.pop y)).symm
    rw [es,after,keep]
    simp only [rename,Op.rename,fx,rename_append,←rename_pairs]
    exact Step.pop (K.rename f) (r.rename f)

end DeathClock
end DequeSplay

