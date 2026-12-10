import Splay.CompilerPinnedRows

/-! Concatenate the actual source rows, including zero-pop sides and any
prescribed initial tree. The constructed word contains only genuine native
events, and its complete length has a fixed linear population bound. -/
namespace DequeSplay.RightCompiler.Pinned
open SplayTree Solution.EmptyingMod1.EmptyingSimInternal

private theorem glue (m : Nat) (g : Fin (m+1)→DequeSplay.Tree) (p f : Fin m→Nat)
    (rows : ∀i, ∃a k,Row (g i.castSucc) (g i.succ) a (p i) k (f i)) :
    ∃a k,History (g 0) (g (Fin.last m)) a (∑i,p i) k (∑i,f i) := by
  induction m with
  | zero => exact ⟨0,0,by simpa using (History.nil (g 0))⟩
  | succ m ih =>
    obtain ⟨a,k,r⟩:=rows 0
    obtain ⟨b,l,h⟩:=ih (fun i=>g i.succ) (fun i=>p i.succ) (fun i=>f i.succ)
      (fun i=>rows i.succ)
    refine ⟨a+b,k+l,?_⟩
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    exact History.cons r h

theorem arm (h_3_2 : Ty_lem_3_2) {α : Type} [LinearOrder α] {m : Nat}
    {init : BST α} {ops : Fin m→DequeOp α} (asn : ThreeWayKeyAssignment init ops) :
    ∃w, NativeRun .nil w .nil ∧ w.length≤29*popCount ops ∧ asn.cPopU≤nativeCost .nil w ∧ (∀x,Op.pushMax x ∉ w) := by
  classical
  let g (t : Fin (m+1)):=tree (simTreeAt asn t)
  let p (i : Fin m) : Nat := if (asn.opsR i).isPop then 1 else 0
  let f (i : Fin m) : Nat := if (asn.opsR i).isPop then
    ((popCascadePairs (asn.treeAt i.castSucc)).filter (fun z=>z.1∈asn.VL∧z.2∈asn.VL)).length else 0
  obtain ⟨a,k,H⟩:=glue m g p f (source_row h_3_2 asn)
  have counts : ∑i,p i=popCount ops := by
    rw [popCount,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hk:=asn.hKind i
    rcases h1 : ops i with _|_|_|_ <;> rcases h2 : asn.opsR i with _|_|_|_ <;>
      simp [p,h1,h2,DequeOp.isPop,DequeOp.sameKind] at hk ⊢
  have endState : g (Fin.last m)=.nil := by simp [g,simTreeAt_last_eq_nil,tree]
  rw [endState,counts] at H
  have sorted : (g 0).Ordered := by
    change (tree (simTreeAt asn 0)).inorder.Pairwise (·<·)
    rw [tree_inorder]
    exact (IsBST_iff_toKeyList_sorted _).mp (simTreeAt_props asn 0).2.1
  exact compile_emptying sorted H
end DequeSplay.RightCompiler.Pinned
