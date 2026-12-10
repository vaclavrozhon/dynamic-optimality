import Geometry.TraversalGenuine
import Geometry.TraversalLossLinear
import Mathlib.Data.Nat.Find

/-! A chronological forest of independent Greedy split components.
Each list consists of the last heights of its keys in sorted key order.
A step may choose any current component and any key inside it. -/
namespace TraversalReview.GreedySplit
open DequeSplit
open DequeHeights (scanFrom)

def leftRay (s x : Int) (L : List Int) := (scanFrom s x L.reverse).reverse
def rightRay (s x : Int) (R : List Int) := scanFrom s x R

/-- Actual chronological transitions; the arbitrary permutation selects a component.
The source is removed. Descendants on either side retain their freshly updated heights. -/
inductive Run : Int → List (List Int) → Nat → Nat → Prop where
  | stop (s : Int) (f : List (List Int)) : Run s f 0 0
  | split (s x : Int) (L R : List Int) (F rest : List (List Int)) (m c : Nat)
      (choose : F.Perm ((L ++ x :: R) :: rest))
      (next : Run (s+1) (leftRay s x L :: rightRay s x R :: rest) m c) :
      Run s F (m+1) (1+(leftRay s x L).count s+(rightRay s x R).count s+c)

private abbrev Ready (s : Int) (hs : List Int) := ∀v∈hs,v<s

private def Feasible (s : Int) (hs : List Int) (b : Nat) : Prop :=
  ∃ T : Tree, T.size=hs.length ∧ T.ordered ∧ (∀t∈T.times,s≤t) ∧ b≤T.cost hs

private theorem feasible_zero (s : Int) (hs : List Int) : Feasible s hs 0 := by
  induction hs generalizing s with
  | nil => exact ⟨.nil,rfl,trivial,by simp [Tree.times],Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨r,dim,ord,later,_⟩:=ih (s+1)
    refine ⟨.node .nil s false r,by simp [Tree.size,dim,Nat.add_comm],?_,?_,Nat.zero_le _⟩
    · refine ⟨?_,trivial,ord⟩
      intro t ht
      have := later t (by simpa [Tree.times] using ht)
      omega
    · intro t ht
      rcases (show t=s ∨ t∈r.times by simpa [Tree.times] using ht) with rfl|member
      · exact le_rfl
      · have := later t member; omega

private noncomputable def capacity (C : Nat) (s : Int) (hs : List Int) : Nat := by
  classical exact Nat.findGreatest (Feasible s hs) (C*hs.length)

private theorem feasible_capacity (C : Nat) (s : Int) (hs : List Int) :
    Feasible s hs (capacity C s hs) := by
  classical exact Nat.findGreatest_spec (Nat.zero_le _) (feasible_zero s hs)

private theorem capacity_le (C : Nat) (s : Int) (hs : List Int) : capacity C s hs≤C*hs.length := by
  classical exact Nat.findGreatest_le _

private theorem capacity_later (C : Nat) (s : Int) (hs : List Int) :
    capacity C (s+1) hs≤capacity C s hs := by
  classical
  apply Nat.le_findGreatest (capacity_le C (s+1) hs)
  obtain ⟨T,dim,ord,later,paid⟩:=feasible_capacity C (s+1) hs
  exact ⟨T,dim,ord,fun t m=>by have := later t m; omega,paid⟩

private theorem capacity_split (C : Nat)
    (bound : ∀(T : Tree)(hs : List Int), hs.length=T.size→T.ordered→T.Fresh hs→T.cost hs≤C*T.size)
    (s x : Int) (L R : List Int) (cool : Ready s (L++x::R)) :
    1+(leftRay s x L).count s+(rightRay s x R).count s+
      capacity C (s+1) (leftRay s x L)+capacity C (s+1) (rightRay s x R)
      ≤capacity C s (L++x::R) := by
  classical
  obtain ⟨l,dl,ol,tl,bl⟩:=feasible_capacity C (s+1) (leftRay s x L)
  obtain ⟨r,dr,orr,tr,br⟩:=feasible_capacity C (s+1) (rightRay s x R)
  simp [leftRay,rightRay] at dl dr
  let T := DequeSplit.Tree.node l s false r
  have dim : T.size=(L++x::R).length := by simp [T,Tree.size,dl,dr]; omega
  have ord : T.ordered := by
    refine ⟨?_,ol,orr⟩
    intro t ht
    rcases List.mem_append.mp ht with m|m
    · have := tl t m;omega
    · have := tr t m;omega
  have later : ∀ t∈T.times,s≤t := by
    intro t ht
    rcases List.mem_cons.mp ht with eq|m
    · omega
    · exact (ord.1 t m).le
  have cold : T.Fresh (L++x::R) := fun t ht z hz=>lt_of_lt_of_le (cool z hz) (later t ht)
  have pay := Tree.cost_split l r s false L R x dl.symm
  have paid : 1+(leftRay s x L).count s+(rightRay s x R).count s+
      capacity C (s+1) (leftRay s x L)+capacity C (s+1) (rightRay s x R) ≤ T.cost (L++x::R) := by
    unfold T
    rw [pay]
    change _≤1+(leftRay s x L).count s+(rightRay s x R).count s+l.cost (leftRay s x L)+r.cost (rightRay s x R)
    omega
  apply Nat.le_findGreatest
  · exact paid.trans (dim ▸ bound T _ dim.symm ord cold)
  · exact ⟨T,dim,ord,later,paid⟩

private theorem forest_later (C : Nat) (s : Int) (F : List (List Int)) :
    (F.map (capacity C (s+1))).sum≤(F.map (capacity C s)).sum := by
  induction F with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (capacity_later C s h) ih

private theorem run_paid (C : Nat)
    (bound : ∀(T : Tree)(hs : List Int),hs.length=T.size→T.ordered→T.Fresh hs→T.cost hs≤C*T.size)
    {s F m c} (run : Run s F m c) (cool : ∀hs∈F,Ready s hs) :
    m≤c ∧ c≤(F.map (capacity C s)).sum := by
  induction run with
  | stop => exact ⟨by omega,Nat.zero_le _⟩
  | split s x L R F rest m c choose next ih =>
    have cold : Ready s (L++x::R) := cool _ (choose.mem_iff.mpr List.mem_cons_self)
    have tail (hs) (mem : hs∈rest) : Ready s hs := cool _ (choose.mem_iff.mpr (List.mem_cons_of_mem _ mem))
    have nc : ∀hs∈leftRay s x L::rightRay s x R::rest,Ready (s+1) hs := by
      intro hs hm v hv
      rcases List.mem_cons.mp hm with rfl|more
      · have got := List.mem_reverse.mp hv
        rcases scan_mem s x L.reverse got with rfl|old
        · omega
        · have := cold v (List.mem_append_left _ (List.mem_reverse.mp old)); omega
      rcases List.mem_cons.mp more with rfl|rem
      · rcases scan_mem s x R hv with rfl|old
        · omega
        · have := cold v (List.mem_append_right _ (List.mem_cons_of_mem _ old)); omega
      · have := tail _ rem v hv; omega
    obtain ⟨lo,hi⟩:=ih nc
    have nextSum := forest_later C s rest
    have invoice:=capacity_split C bound s x L R cold
    rw [(choose.map (capacity C s)).sum_eq]
    simp only [List.map_cons,List.sum_cons] at hi ⊢
    omega

/-- For arbitrary initial heights and any interleaving of splits, the work lies
between the number of requested pivots and a fixed constant times the starting size.
This includes incomplete histories. -/
theorem arbitrary_interleaving :
    ∃ C : Nat, ∀ (s : Int) (hs : List Int) (m c : Nat), (∀v∈hs,v<s) →
      Run s [hs] m c → m≤c ∧ c≤C*hs.length := by
  obtain ⟨C,gen⟩:=DequeTraversal.Trace.generalized_linear
  refine ⟨C,?_⟩
  intro s hs m c cool run
  have bound (T : Tree) (zs : List Int) (dim : zs.length=T.size) (ord : T.ordered) (fresh : T.Fresh zs) :
      T.cost zs≤C*T.size := by
    obtain ⟨z,same⟩:=T.genuine_cost zs 0
    rw [←same]
    exact gen T z zs dim ord fresh
  have ready : ∀ys∈[hs],Ready s ys := by simpa using cool
  obtain ⟨lo,hi⟩:=run_paid C bound run ready
  exact ⟨lo,(by simpa using hi : c≤capacity C s hs) |>.trans (capacity_le C s hs)⟩

end TraversalReview.GreedySplit
#print axioms TraversalReview.GreedySplit.arbitrary_interleaving
