import SplayLaminar.GeometricCost

/-! Each retained pivot has a descendant retained leaf in its original
input subtree. At most one more leaf than retained forks is used. -/
namespace SplayLaminar.Mixed.Center
open BinaryTree SplayOrdinary SplayTree SplayLaminar.Preorder SplayLaminar.Preorder.Retained SplayTraversal.Public
noncomputable section

def tips : Tree → List Nat
  | .nil => []
  | .node x l r => if occupied l || occupied r then tips l ++ tips r else [x]

theorem count_tips (A:Tree) : (tips A).length=(forks A).length+(occupied A).toNat := by
  induction A with
  | nil=>rfl
  | node x l r il ir=>
    cases l <;> cases r <;> simp [tips,SplayTraversal.Public.forks,occupied] at * <;> omega

theorem tips_budget {A:Tree} (bst:A.IsBST) : (tips A).length≤(forksOf A).card+1 := by
  have unique:=((SplayPath.preorder_perm A).nodup_iff.2 ((IsBST_iff_toKeyList_sorted _).1 bst).nodup).sublist (forks_sublist A)
  rw [count_tips,forksOf,List.toFinset_card_of_nodup unique]
  cases occupied A <;> simp

theorem tip_mem {A:Tree} {c:Nat} (mem:c∈tips A) : c∈A := by
  induction A with
  | nil=>simp [tips] at mem
  | node x l r il ir=>
    unfold tips at mem
    split at mem
    · rcases List.mem_append.1 mem with lm|rm
      · exact .left (il lm)
      · exact .right (ir rm)
    · simp only [List.mem_singleton] at mem
      exact mem_node_iff.2 (.inl mem)

private theorem exists_tip {A:Tree} {x:Nat} (mem:x∈A) : ∃c,c∈tips A := by
  have live:occupied A=true:=by cases A <;> simp_all [occupied]
  have one:1≤(tips A).length:=by rw [count_tips,live];simp
  cases eq:tips A with
  | nil=>simp [eq] at one
  | cons a l=>exact ⟨a,by simp⟩

theorem tip_below {Q A:Tree} (top:Top A Q) (bst:Q.IsBST)
    {q:Request} (qm:q∈requests Q) (own:q.key∈A) : ∃c,c∈tips A ∧ c∈q.tree := by
  induction top with
  | empty=>exact (not_mem_nil _ own).elim
  | @grow x l r L R tl tr il ir=>
    rcases List.mem_cons.1 qm with same|tail
    · subst q
      obtain ⟨c,m⟩:=exists_tip own
      exact ⟨c,m,(Top.grow tl tr).retains (tip_mem m)⟩
    · rcases List.mem_append.1 tail with lm|rm
      · have inL:=request_in lm
        have below:=lt_of_IsBST_left _ _ _ bst inL
        have kl:q.key∈l:=by
          rcases mem_node_iff.1 own with eq|yes|no
          · omega
          · exact yes
          · exact (lt_asymm below (gt_of_IsBST_right _ _ _ bst (tr.retains no))).elim
        have live:occupied l=true:=by cases l <;> simp_all [occupied]
        obtain ⟨c,cm,sub⟩:=il (IsBST_left_of_IsBST bst) lm kl
        exact ⟨c,by simp [tips,live,cm],sub⟩
      · have inR:=request_in rm
        have above:=gt_of_IsBST_right _ _ _ bst inR
        have kr:q.key∈r:=by
          rcases mem_node_iff.1 own with eq|no|yes
          · omega
          · exact (lt_asymm (lt_of_IsBST_left _ _ _ bst (tl.retains no)) above).elim
          · exact yes
        have live:occupied r=true:=by cases r <;> simp_all [occupied]
        obtain ⟨c,cm,sub⟩:=ir (IsBST_right_of_IsBST bst) rm kr
        exact ⟨c,by simp [tips,live,cm],sub⟩
end
end SplayLaminar.Mixed.Center
#print axioms SplayLaminar.Mixed.Center.tip_below
