import Geometry.IntervalPhaseRun

/-! A rank-word description of expanding consecutive phases. A right step
takes the next block at the right end of the served hull. Reflection permits
the corresponding left step without changing any rank comparisons. -/
namespace DequeSplit.IntervalPhases
open DequeHeights DequePathSearch
noncomputable section

structure Layout where
  left : Blocks
  past : Blocks
  right : Blocks

namespace Layout

def array (S:Layout) := S.left.flatten.reverse++S.past.flatten++S.right.flatten
def credit (S:Layout) := waiting S.left+served S.past+waiting S.right
def good (S:Layout) := Proper S.left ∧ Proper S.past ∧ Proper S.right
def face (S:Layout) : Layout := ⟨S.right,flip S.past,S.left⟩

@[simp] theorem array_face (S:Layout) : S.face.array=S.array.reverse := by
  simp [face,array,List.append_assoc]

@[simp] theorem credit_face (S:Layout) : S.face.credit=S.credit := by
  simp [face,credit,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem good_face (S:Layout) (g:S.good) : S.face.good := by
  refine ⟨g.2.2,?_,g.1⟩
  intro c m
  obtain ⟨d,h,rfl⟩:=List.mem_map.mp m
  simpa using g.2.1 d (List.mem_reverse.mp h)

end Layout

/-- All phase judgments mention original physical zero-based ranks, with
the input and output block widths measured at phase boundaries. -/
inductive Plan (C:Nat) : List Nat → Nat → List Nat → List Nat → Prop where
  | stop (a:List Nat) (b:Nat) (r:List Nat) : Plan C a b r []
  | right {a r w u : List Nat} {b n:Nat} (legal:∀i∈w,i<n)
      (within:∀t:Int,∀xs:List Int,xs.length=n → Below t xs → searchCost t xs w ≤ C*n)
      (tail:Plan C a (b+n) r u) :
      Plan C a b (n::r) (w.map (a.sum+b+·)++u)
  | mirror {a r w:List Nat} {b:Nat} (opposite:Plan C r b a w) :
      Plan C a b r (w.map (flipRank (a.sum+b+r.sum)))

theorem Plan.valid {C a b r w} (p:Plan C a b r w) : ∀i∈w,i<a.sum+b+r.sum := by
  induction p with
  | stop => simp
  | right legal _ _ ih =>
    intro i m
    simp only [List.mem_append,List.mem_map] at m
    rcases m with ⟨j,jm,rfl⟩|t
    · have :=legal _ jm; simp only [List.sum_cons]; omega
    · have :=ih _ t; simp only [List.sum_cons]; omega
  | mirror _ ih =>
    intro i m
    obtain ⟨j,jm,rfl⟩:=List.mem_map.mp m
    have := ih _ jm
    unfold flipRank; omega

end
end DequeSplit.IntervalPhases
