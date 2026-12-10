import SplayLaminar.RetainedFrontier

/-! Exact additivity of actual row charges under a retained cut. -/
namespace SplayLaminar.Preorder.Retained
open BinaryTree SplayTree SplayOrdinary SplayPath Finset Classical
noncomputable section

def mass (f:Nat→Nat) (T:Tree) := ((preorder T).map f).sum

theorem Top.sublist {U T:Tree} (top:Top U T) : (preorder U).Sublist (preorder T) := by
  induction top with
  | empty=>simp [preorder]
  | grow _ _ l r=>exact List.Sublist.cons_cons _ (l.append r)

theorem cut_mass (f:Nat→Nat) {T U C:Tree} (old:Top U T) (cut:Top C U) :
    mass f U = mass f C + ((blocks T U C).map (fun B=>mass f B.2)).sum := by
  induction cut generalizing T with
  | empty=>
    cases old <;> simp [blocks,mass,preorder]
  | @grow p a b x y cl cr il ir=>
    cases old with
    | grow l r=>
      have lm:=il l
      have rm:=ir r
      simp only [blocks,List.map_append,List.sum_append]
      simp only [mass,preorder,List.map_cons,List.map_append,List.sum_cons,List.sum_append] at *
      omega

theorem nodup_top {T U:Tree} (bst:T.IsBST) (top:Top U T) :
    (preorder U).Nodup := ((preorder_perm T).nodup_iff.2 ((IsBST_iff_toKeyList_sorted _).1 bst).nodup).sublist top.sublist

theorem to_keys (T:Tree) : (preorder T).toFinset=keys T := by
  ext x
  exact List.mem_toFinset.trans ((preorder_perm T).mem_iff.trans (List.mem_toFinset.symm))

theorem key_mass (f:Nat→Nat) {T U:Tree} (bst:T.IsBST) (top:Top U T) :
    (∑x∈keys U,f x) = mass f U := by
  rw [←to_keys U]
  exact List.sum_toFinset f (nodup_top bst top)

theorem size_mass {T U:Tree} (bst:T.IsBST) (top:Top U T) : (keys U).card=mass (fun _=>1) U := by
  simpa using key_mass (fun _=>1) bst top

variable (H:Execution)

def atKey (f:Nat→Nat) (x:Nat) := ∑i∈range H.dates,if (H.row i).key=x then f i else 0

theorem actual_mass (f:Nat→Nat) {T U:Tree} (bst:T.IsBST) (top:Top U T) :
    (∑t∈H.rowsOf (keys U),f t)=mass (atKey H f) U := by
  rw [←key_mass _ bst top]
  unfold atKey Execution.rowsOf
  rw [sum_filter,sum_comm]
  apply sum_congr rfl
  intro j mem
  simp [Finset.sum_ite_eq]

#print axioms cut_mass
#print axioms actual_mass
end
end SplayLaminar.Preorder.Retained
