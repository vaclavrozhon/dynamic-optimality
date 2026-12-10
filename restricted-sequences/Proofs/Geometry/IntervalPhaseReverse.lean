import Geometry.MixedDFSState

/-! Mirror a literal static-dictionary execution at its actual input size. -/
namespace DequeSplit.IntervalPhases
open DequeHeights DequePathSearch

def flipRank (n i:Nat) := n-1-i

theorem searchAt_flip (t : Int) (xs : List Int) (i:Nat) (legal:i<xs.length) :
    searchAt t xs.reverse (flipRank xs.length i)=(searchAt t xs i).reverse := by
  obtain ⟨L,x,R,rfl,li,_⟩ := split_exists i ((xs.length-i)-1) xs (by omega)
  subst i
  have swap:(L++x::R).reverse=R.reverse++x::L.reverse:=by simp
  have idx:flipRank (L++x::R).length L.length=R.reverse.length:=by simp [flipRank]
  rw [swap,idx,searchAt_split,searchAt_split]
  simp [searchRow,List.append_assoc]

private theorem step_len (t : Int) (xs : List Int) (i:Nat) (legal:i<xs.length) :
    (searchAt t xs i).length=xs.length := by
  obtain ⟨L,x,R,rfl,li,_⟩:=split_exists i ((xs.length-i)-1) xs (by omega)
  subst i;rw [searchAt_split];simp [searchRow]

theorem advance_flip (t:Int) (xs:List Int) (w:List Nat) (valid:∀i∈w,i<xs.length) :
    advance t xs.reverse (w.map (flipRank xs.length))=(advance t xs w).reverse :=by
  induction w generalizing t xs with
  | nil=>rfl
  | cons k w ih=>
    have idx:=valid k (by simp)
    have dim:=step_len t xs k idx
    simp only [List.map_cons,advance,searchAt_flip t xs k idx]
    simpa only [dim] using ih (t+1) (searchAt t xs k) (fun i m=>dim ▸ valid i (by simp [m]))

theorem cost_flip (t:Int) (xs:List Int) (w:List Nat) (valid:∀i∈w,i<xs.length) :
    searchCost t xs.reverse (w.map (flipRank xs.length))=searchCost t xs w :=by
  induction w generalizing t xs with
  | nil=>rfl
  | cons k w ih=>
    have idx:=valid k (by simp)
    have dim:=step_len t xs k idx
    simp only [List.map_cons,searchCost,searchAt_flip t xs k idx,List.count_reverse]
    rw [show searchCost (t+1) (searchAt t xs k).reverse (w.map (flipRank xs.length))=
      searchCost (t+1) (searchAt t xs k) w by
        simpa only [dim] using ih (t+1) (searchAt t xs k) (fun i m=>dim ▸ valid i (by simp [m]))]
end DequeSplit.IntervalPhases
#print axioms DequeSplit.IntervalPhases.advance_flip
#print axioms DequeSplit.IntervalPhases.cost_flip
