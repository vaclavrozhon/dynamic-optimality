import Geometry.IntervalPhaseRow

/-! A whole phase compares the true dictionary, rank by rank and row by
row, with the isolated block on its inherited starting profile. -/
namespace DequeSplit.IntervalPhases.Frame
open DequeHeights DequePathSearch DequeSplit.Mixed
noncomputable section

theorem run (F:Frame) (t:Int) (w:List Nat) (legal:∀i∈w,i<F.active.length)
    (g:F.good) (old:Below t F.array) :
    ∃Y:Frame, Y.good ∧ sizes Y.left=sizes F.left ∧ sizes Y.past=sizes F.past ∧
      sizes Y.right=sizes F.right ∧ Y.active=advance t F.active w ∧
      Y.array=advance t F.array (w.map (F.prefixSize+·)) ∧
      searchCost t F.array (w.map (F.prefixSize+·))+Y.credit ≤
        searchCost t F.active w+F.credit+8*w.length := by
  induction w generalizing t F with
  | nil => exact ⟨F,g,rfl,rfl,rfl,rfl,rfl,by simp [searchCost]⟩
  | cons i w ih =>
    have bound:=legal i List.mem_cons_self
    obtain ⟨L,x,R,eq,ln,_⟩:=split_exists i ((F.active.length-i)-1) F.active (by omega)
    subst i
    let U:=F.next t L x R
    have eqA:U.active=searchAt t F.active L.length:=by rw [eq,searchAt_split];rfl
    have eqF:U.array=searchAt t F.array (F.prefixSize+L.length):=(F.next_row t L x R eq g).symm
    have stable:=F.next_prefixSize t L x R g
    have same:U.active.length=F.active.length:=by simp [U,next,searchRow,eq]
    have nextOld:Below (t+1) U.array:=by
      have z:=(advance_info t F.array [F.prefixSize+L.length] old).2
      simpa only [eqF,advance,List.length_singleton,Nat.cast_one] using z
    obtain ⟨Y,yg,yl,yp,yr,ya,yf,paid⟩:=ih U (t+1) (fun j hj=>same ▸ legal j (by simp [hj]))
      (F.next_good t L x R g) nextOld
    have pos:U.prefixSize=F.prefixSize:=stable
    simp only [pos] at yf paid
    refine ⟨Y,yg,?_,?_,?_,?_,?_,?_⟩
    · simpa [U,next] using yl
    · simpa [U,next] using yp
    · simpa [U,next] using yr
    · simpa only [advance,←eqA] using ya
    · simpa only [List.map_cons,advance,←eqF] using yf
    · have row:=F.next_charge t L x R eq g old
      change U.array.count t+U.credit ≤ U.active.count t+F.credit+8 at row
      simp only [List.map_cons,searchCost,←eqA,←eqF,List.length_cons]
      omega

end
end DequeSplit.IntervalPhases.Frame
