import SplayLaminar.RetainedLocal

/-! Pieces hanging from an arbitrary retained upper prefix. Each pair stores
the original ambient input subtree and the retained lower subtree. -/
namespace SplayLaminar.Preorder.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
noncomputable section

def blocks : Tree → Tree → Tree → List (Tree×Tree)
  | _, .nil, _ => []
  | t, h@(.node _ _ _), .nil => [(t,h)]
  | .node _ l r, .node _ a b, .node _ c d => blocks l a c ++ blocks r b d
  | .nil, .node _ _ _, .node _ _ _ => []

private theorem node_forks (p:Nat) (a b:Tree) {x:Nat} :
    x∈forksOf (.node p a b) ↔
    (x=p ∧ SplayTraversal.Public.occupied a=true ∧ SplayTraversal.Public.occupied b=true) ∨
       x∈forksOf a ∨ x∈forksOf b := by
  cases eq:SplayTraversal.Public.occupied a <;> cases eq':SplayTraversal.Public.occupied b <;>
    simp [forksOf,SplayTraversal.Public.forks,eq,eq']

theorem lower_left {p:Nat} {a b l r:Tree} (bst:(BinaryTree.node p l r).IsBST) (lh:Top a l) (rh:Top b r) :
    forksOf (.node p a b)∩keys l=forksOf a := by
  ext x
  rw [mem_inter,node_forks,keys_mem]
  constructor
  · rintro ⟨(⟨eq,_⟩|good|bad),inL⟩
    · exact (ne_of_lt (lt_of_IsBST_left _ _ _ bst inL) eq).elim
    · exact good
    · exact (lt_asymm (lt_of_IsBST_left _ _ _ bst inL)
           (gt_of_IsBST_right _ _ _ bst (rh.retains (keys_mem.1 (forks_names _ bad))))).elim
  · intro good
    exact ⟨.inr (.inl good),lh.retains (keys_mem.1 (forks_names _ good))⟩

theorem lower_right {p:Nat} {a b l r:Tree} (bst:(BinaryTree.node p l r).IsBST) (lh:Top a l) (rh:Top b r) :
    forksOf (.node p a b)∩keys r=forksOf b := by
  ext x
  rw [mem_inter,node_forks,keys_mem]
  constructor
  · rintro ⟨(⟨eq,_⟩|bad|good),inR⟩
    · exact (ne_of_gt (gt_of_IsBST_right _ _ _ bst inR) eq).elim
    · exact (lt_asymm (gt_of_IsBST_right _ _ _ bst inR)
           (lt_of_IsBST_left _ _ _ bst (lh.retains (keys_mem.1 (forks_names _ bad))))).elim
    · exact good
  · intro good
    exact ⟨.inr (.inr good),rh.retains (keys_mem.1 (forks_names _ good))⟩

private theorem top_inter {A X Y:Finset Nat} (sub:X⊆Y) : A∩X=(A∩Y)∩X := by
  ext x
  simp only [mem_inter]
  exact ⟨fun h=>⟨⟨h.1,sub h.2⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩

theorem block_spec {T U C:Tree} (old:Top U T) (cut:Top C U) (bst:T.IsBST)
    {B:Tree×Tree} (member:B∈blocks T U C) :
    WholeSubtree B.1 T ∧ Top B.2 B.1 ∧ B.2≠.nil ∧ forksOf U∩keys B.1=forksOf B.2 := by
  induction cut generalizing T B with
  | empty h=>
    cases old with
    | empty=>simp [blocks] at member
    | @grow p a b l r lh rh=>
      simp only [blocks,List.mem_singleton] at member
      subst B
      refine ⟨.root,.grow lh rh,by simp,inter_eq_left.2 ?_⟩
      intro k km
      exact keys_mem.2 ((Top.grow lh rh).retains (keys_mem.1 (forks_names _ km)))
  | @grow p ul ur vl vr cl cr il ir=>
    cases old with
    | @grow _ _ _ l r lh rh=>
      rcases List.mem_append.1 member with lm|rm
      · obtain ⟨wh,ret,ne,eq⟩:=il lh (IsBST_left_of_IsBST bst) lm
        refine ⟨.left wh,ret,ne,?_⟩
        rw [top_inter (A:=forksOf (.node p vl vr)) (Y:=keys l) (fun _ h=>keys_mem.2 (wh.key_mem (keys_mem.1 h))),
            lower_left bst lh rh,eq]
      · obtain ⟨wh,ret,ne,eq⟩:=ir rh (IsBST_right_of_IsBST bst) rm
        refine ⟨.right wh,ret,ne,?_⟩
        rw [top_inter (A:=forksOf (.node p vl vr)) (Y:=keys r) (fun _ h=>keys_mem.2 (wh.key_mem (keys_mem.1 h))),
            lower_right bst lh rh,eq]

#print axioms block_spec
end
end SplayLaminar.Preorder.Retained
