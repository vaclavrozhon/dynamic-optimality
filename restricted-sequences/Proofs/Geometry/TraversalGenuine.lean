import Geometry.TraversalRealize

namespace DequeSplit
open DequeHeights

def Ceilings.constant (M : Int) : Ceilings := ⟨fun _=>M,fun _=>M⟩

theorem Tree.genuine_rows (T : DequeSplit.Tree) (xs : List Int) (b : Nat) (M : Int)
    (zero : 0≤M) (old : ∀v∈xs,v≤M) (dates : ∀s∈T.times,s≤M) :
    T.genRows (.constant M) xs b=T.rows xs b := by
  induction T generalizing xs b with
  | nil => rfl
  | node l s d r ih jh =>
    have clock : s≤M := dates s (by simp [Tree.times])
    let p := (xs.drop l.size).headD 0
    have hp : p≤M := by
      dsimp [p]; cases e : xs.drop l.size with
      | nil => simpa using zero
      | cons x tail =>
        exact old _ (List.mem_of_mem_drop (show x∈xs.drop l.size by simp [e]))
    have lm : ∀v∈scanBack s p (xs.take l.size),v≤M := by
      intro v mem
      rcases scan_mem s p _ (List.mem_reverse.mp mem) with eq|m
      · omega
      · exact old _ (List.mem_of_mem_take (List.mem_reverse.mp m))
    have rm : ∀v∈DequeHeights.scanFrom s p (xs.drop (l.size+1)),v≤M := by
      intro v mem
      rcases scan_mem s p _ mem with eq|m
      · omega
      · exact old _ (List.mem_of_mem_drop m)
    have ldate : ∀q∈l.times,q≤M := fun q h => dates q (by simp [Tree.times,h])
    have rdate : ∀q∈r.times,q≤M := fun q h => dates q (by simp [Tree.times,h])
    have cut : min M p=p := by omega
    simp only [Tree.genRows,Tree.rows,Ceilings.constant]
    have e : (xs.drop l.size).headD 0=p := rfl
    rw [e]
    have el := ih _ b lm ldate
    have er := jh _ (b+l.size+1) rm rdate
    simp only [Ceilings.constant] at el er
    rw [cut,el,er]
    rfl

theorem Tree.genuine_cost (T : DequeSplit.Tree) (xs : List Int) (b : Nat) :
    ∃C:Ceilings,T.genCost C xs b=T.cost xs := by
  let M := top (0::(xs++T.times))
  have h0 : 0≤M := le_top (by simp : (0:Int)∈0::(xs++T.times))
  have old : ∀v∈xs,v≤M := fun v h => le_top (by simp [h] : v∈0::(xs++T.times))
  have dates : ∀v∈T.times,v≤M := fun v h => le_top (by simp [h] : v∈0::(xs++T.times))
  refine ⟨.constant M,?_⟩
  rw [Tree.genCost,T.genuine_rows xs b M h0 old dates,rows_volume]

end DequeSplit

namespace DequeTraversal.Trace
open DequeSplit

theorem realize_genuine (T : Tree) (xs : List Int) (dim : xs.length=T.size)
    (ord : T.ordered) (fresh : T.Fresh xs) :
    ∃A : Trace T.size,A.degreeOfDates (List.range T.size)=T.cost xs ∧
      A.forkDates.length=T.branchCount := by
  obtain ⟨C,eq⟩ := T.genuine_cost xs 0
  obtain ⟨A,fee,forks⟩ := realize_cost T C xs dim ord fresh
  exact ⟨A,fee.trans eq,forks⟩

end DequeTraversal.Trace
