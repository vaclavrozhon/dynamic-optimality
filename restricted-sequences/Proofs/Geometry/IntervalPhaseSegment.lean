import Geometry.IntervalPhaseLocal
import Geometry.IntervalPhasePlanOps

/-! A reusable interval occupying a consecutive set of ranks. Its addressing
contract applies with arbitrary waiting intervals beyond either end. -/
namespace DequeSplit.IntervalPhases
open DequeHeights DequePathSearch
noncomputable section
structure Segment (C n:Nat) (w:List Nat) where
  left : List Nat
  right : List Nat
  width : left.sum+right.sum=n
  posLeft : ∀i∈left,0 < i
  posRight : ∀i∈right,0 < i
  extend : ∀(A R u:List Nat),Plan C A n R u →
    Plan C (left++A) 0 (right++R) (shift A.sum w++u)

namespace Segment

def empty (C:Nat) : Segment C 0 [] where
  left:=[]
  right:=[]
  width:=rfl
  posLeft:=fun _ m=>by contradiction
  posRight:=fun _ m=>by contradiction
  extend:=fun _ _ _ p=>p

def single {C n w} (q:Local C n w) : Segment C n w := by
  by_cases h:n=0
  · subst n
    have no:w=[]:=List.eq_nil_iff_forall_not_mem.mpr (fun i m=>by have :=q.legal i m;omega)
    subst w;exact empty C
  · refine ⟨[],[n],by simp,fun _ m=>by contradiction,?_,?_⟩
    · intro i m;simp only [List.mem_singleton] at m;omega
    · intro A R u p
      simpa [shift] using Plan.right q.legal q.fee (by simpa using p : Plan C A (0+n) R u)

private theorem shift_twice (a b:Nat) (w:List Nat) : shift a (shift b w)=shift (a+b) w := by
  simp [shift,List.map_map,Function.comp_def,Nat.add_assoc]

def addRight {C n v m w} (S:Segment C n v) (q:Local C m w) :
    Segment C (n+m) (v++shift n w) := by
  by_cases z:m=0
  · subst m
    have no:w=[]:=List.eq_nil_iff_forall_not_mem.mpr (fun i h=>by have:=q.legal i h;omega)
    subst w;simpa [shift] using S
  · refine ⟨S.left,S.right++[m],?_,S.posLeft,?_,?_⟩
    · have w0:=S.width;simp;omega
    · intro i h
      rcases List.mem_append.mp h with a|a
      · exact S.posRight i a
      · simp only [List.mem_singleton] at a;omega
    · intro A R u tail
      have last:=Plan.right q.legal q.fee tail
      have all:=S.extend A (m::R) _ last
      simpa only [shift,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc,
        List.append_assoc,List.singleton_append] using all

def addLeft {C n v m w} (S:Segment C n v) (q:Local C m w) :
    Segment C (m+n) (shift m v++w) := by
  by_cases z:m=0
  · subst m
    have no:w=[]:=List.eq_nil_iff_forall_not_mem.mpr (fun i h=>by have:=q.legal i h;omega)
    subst w;simpa [shift] using S
  · refine ⟨S.left++[m],S.right,?_,?_,S.posRight,?_⟩
    · have w0:=S.width;simp;omega
    · intro i h
      rcases List.mem_append.mp h with a|a
      · exact S.posLeft i a
      · simp only [List.mem_singleton] at a;omega
    · intro A R u tail
      have last:=Plan.left q.legal q.fee (by simpa [Nat.add_comm] using tail : Plan C A (n+m) R u)
      have all:=S.extend (m::A) R _ last
      simp only [shift,List.map_append,List.map_map,Function.comp_def,List.sum_cons,List.append_assoc,
        List.singleton_append] at all ⊢
      convert all using 1
      congr 3
      funext i
      omega

private theorem count_le_sum {a:List Nat} (positive:∀i∈a,0 < i) : a.length≤a.sum := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    have:=positive i List.mem_cons_self
    have:=ih (fun j m=>positive j (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,List.sum_cons];omega

theorem scalar {C n w} (S:Segment C n w) (k:Nat) (t:Int) (xs:List Int)
    (len:xs.length=n) (old:Below t xs) :
    searchCost t xs (w.take k) ≤ (C+10)*n+8*(w.take k).length := by
  have program:Plan C S.left 0 S.right w:=by
    simpa [shift] using S.extend [] [] [] (Plan.stop [] n [])
  let xl:=(xs.take S.left.sum).reverse
  let xr:=xs.drop S.left.sum
  have size:=S.width
  have a:=cut_spec S.left xl (by simp [xl,len]; omega)
  have b:=cut_spec S.right xr (by simp [xr,len]; omega)
  have fits (widths:List Nat) (cs:Blocks) (pos:∀i∈widths,0 < i) (eq:sizes cs=widths) :
      Proper cs := by
    intro c m zero
    have inWidths:c.length∈sizes cs:=List.mem_map_of_mem m
    have:=pos _ (eq ▸ inWidths);simp [zero] at this
  have result:=Plan.cost (cut S.left xl) (cut S.right xr) t
    (by rw [a.1,b.1]; exact program.take k) (fits _ _ S.posLeft a.1) (fits _ _ S.posRight b.1)
    (by simpa [a.2,b.2,xl,xr] using old)
  have al: (cut S.left xl).length=S.left.length:=by simpa [sizes] using congrArg List.length a.1
  have bl: (cut S.right xr).length=S.right.length:=by simpa [sizes] using congrArg List.length b.1
  have lc:=count_le_sum S.posLeft
  have rc:=count_le_sum S.posRight
  rw [a.2,b.2,al,bl] at result
  have xlen:xl.length+xr.length=n:=by simp [xl,xr,len];omega
  rw [xlen] at result
  simp only [xl,xr,List.reverse_reverse,List.take_append_drop] at result
  have ident:(C+10)*n=(C+4)*n+6*n:=by ring
  omega

end Segment
end
end DequeSplit.IntervalPhases
