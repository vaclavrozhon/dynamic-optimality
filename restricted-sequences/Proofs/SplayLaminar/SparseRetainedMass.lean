import SplayLaminar.SparseRetainedWeights
import SplayLaminar.RetainedCut

/-! All physical row bills partition at coefficient one in the query tree. -/
namespace SplayLaminar.Preorder.PartialExecution.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayLaminar.Preorder.Retained
noncomputable section
variable (E:PartialExecution)

def atNatural (f:Fin E.dates→Nat) (t:Nat) := if h:t<E.dates then f ⟨t,h⟩ else 0

theorem date_sum (U:Tree) (f:Fin E.dates→Nat) :
    (∑i∈dateSet E U,f i)=∑t∈datesOf E.skeleton U,atNatural E f t := by
  apply sum_bij (fun i _=>i.val)
  · intro i im
    exact mem_filter.2 ⟨mem_range.2 i.isLt,(mem_filter.1 im).2⟩
  · exact fun _ _ _ _ eq=>Fin.ext eq
  · intro t tm
    obtain ⟨valid,mem⟩:=mem_filter.1 tm
    exact ⟨⟨t,mem_range.1 valid⟩,mem_filter.2 ⟨mem_univ _,mem⟩,rfl⟩
  · intro i _
    simp [atNatural,i.isLt]

theorem dates_cut (f:Fin E.dates→Nat) {T U C:Tree} (bst:T.IsBST) (old:Top U T) (cut:Top C U) :
    (∑i∈dateSet E U,f i) = (∑i∈dateSet E C,f i)+
      ((blocks T U C).map (fun B=>∑i∈dateSet E B.2,f i)).sum := by
  rw [date_sum E U f,date_sum E C f,rows_cut E.skeleton (atNatural E f) bst old cut]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun B _=>(date_sum E B.2 f).symm

theorem date_mask {T U G:Tree} {a b:Fin (E.dates+1)} (top:Top U T)
    (agree:∀x∈T,x∈G ↔ x∈U)
    (window:∀i:Fin E.dates,i∈SplayTraversal.Fringe.during a b ↔ E.word i∈T) :
    (SplayTraversal.Fringe.during a b).filter (fun i=>i.val∈E.skeleton.rowsOf (keys G))=dateSet E U := by
  ext i
  simp only [mem_filter,dateSet,mem_univ,true_and]
  refine ⟨fun ⟨im,keep⟩=>keys_mem.2 ((agree _ ((window i).1 im)).1 (keys_mem.1 (mem_filter.1 keep).2)),?_⟩
  intro mem
  have inside:=top.retains (keys_mem.1 mem)
  exact ⟨(window i).2 inside,mem_filter.2 ⟨mem_range.2 i.isLt,keys_mem.2 ((agree _ inside).2 (keys_mem.1 mem))⟩⟩

#print axioms dates_cut
end
end SplayLaminar.Preorder.PartialExecution.Retained
