import Splay.PublicPathTarget
import Splay.PathCost

/-! Three equivalent descriptions of the static PATH input on arbitrary ordered keys. -/
namespace SplayPath
open BinaryTree SplaySearch
variable {α : Type}

theorem preorder_perm (t : BinaryTree α) : (preorder t).Perm t.toKeyList := by
  induction t with
  | nil => exact .nil
  | node x l r ihl ihr =>
    simpa [preorder,BinaryTree.toKeyList] using
      ((ihl.append ihr).cons x).trans List.perm_middle.symm

theorem PathShape.peel {t : BinaryTree α} (shape : PathShape t) :
    ∃ w : List (End × α), Peel t.toKeyList w ∧
      w.map Prod.snd = preorder t ∧ w.length = t.toKeyList.length := by
  induction shape with
  | empty => exact ⟨[],.done [],rfl,rfl⟩
  | left k _ ih =>
    obtain ⟨w,h,e,n⟩ := ih
    refine ⟨(.right,k)::w,?_,?_,?_⟩
    · simpa [BinaryTree.toKeyList] using Peel.right (x:=k) h
    · simp [preorder,e]
    · simp [BinaryTree.toKeyList,n]
  | right k _ ih =>
    obtain ⟨w,h,e,n⟩ := ih
    refine ⟨(.left,k)::w,?_,?_,?_⟩
    · simpa [BinaryTree.toKeyList] using Peel.left (x:=k) h
    · simp [preorder,e]
    · simp [BinaryTree.toKeyList,n]

theorem visits_untag [LinearOrder α] (t : BinaryTree α) (w : List (End×α)) :
    visits t w = VisitCost t (w.map Prod.snd) := by
  induction w generalizing t with
  | nil => rfl
  | cons k w ih => cases k; simp [visits,VisitCost,ih]

def PeelBound : Prop :=
  ∃ C : Nat, 0<C ∧ ∀ {α : Type} [LinearOrder α] (t : BinaryTree α),
    t.IsBST → ∀ w : List (End×α), Peel t.toKeyList w → w.length=t.toKeyList.length →
    visits t w ≤ C*t.toKeyList.length

theorem pathBound_of_peel (h : PeelBound) : PathBound := by
  obtain ⟨C,pos,bound⟩ := h
  refine ⟨C,pos,?_⟩
  intro α _ initial path bst _ same shape
  obtain ⟨w,peels,keys,full⟩ := shape.peel
  rw [←same] at peels full
  have estimate := bound initial bst w peels full
  simpa [visits_untag,keys,BinaryTree.num_nodes_eq_length_toKeyList] using estimate

theorem complete_peel_tree [LinearOrder α] {dict : List α} {w : List (End×α)}
    (p : Peel dict w) (full : w.length=dict.length) (sorted : dict.Pairwise (·<·)) :
    ∃ t : BinaryTree α, t.IsBST ∧ PathShape t ∧ t.toKeyList=dict ∧ preorder t=w.map Prod.snd := by
  induction p with
  | done rest =>
    have : rest=[] := by simpa using full.symm
    subst rest
    exact ⟨.nil,by simp [SplayTree.IsBST_iff_toKeyList_sorted,BinaryTree.toKeyList],
      .empty,rfl,rfl⟩
  | @left x rest w _ ih =>
    obtain ⟨t,hb,hs,hk,hp⟩ := ih (by simpa using full) (List.pairwise_cons.mp sorted).2
    refine ⟨.node x .nil t,?_,.right _ hs,?_,?_⟩
    · apply (SplayTree.IsBST_iff_toKeyList_sorted _).2
      simpa [BinaryTree.toKeyList,hk] using sorted
    · simp [BinaryTree.toKeyList,hk]
    · simp [preorder,hp]
  | @right x rest w _ ih =>
    obtain ⟨t,hb,hs,hk,hp⟩ := ih (by simpa using full) (List.pairwise_append.mp sorted).1
    refine ⟨.node x t .nil,?_,.left _ hs,?_,?_⟩
    · apply (SplayTree.IsBST_iff_toKeyList_sorted _).2
      simpa [BinaryTree.toKeyList,hk] using sorted
    · simp [BinaryTree.toKeyList,hk]
    · simp [preorder,hp]

theorem pathBound_iff_peelBound : PathBound ↔ PeelBound := by
  refine ⟨?_,pathBound_of_peel⟩
  rintro ⟨C,pos,bound⟩
  refine ⟨C,pos,?_⟩
  intro α _ initial bst w peels full
  obtain ⟨path,hb,shape,keys,pre⟩ := complete_peel_tree peels full
    ((SplayTree.IsBST_iff_toKeyList_sorted _).1 bst)
  simpa [visits_untag,pre,BinaryTree.num_nodes_eq_length_toKeyList] using
    bound initial path bst hb keys.symm shape

theorem pathBound_iff_rotationBound : PathBound ↔ RotationBound := by
  constructor
  · rintro ⟨C,pos,bound⟩
    refine ⟨C,pos,?_⟩
    intro α _ t p hb hp keys shape
    specialize bound t p hb hp keys shape
    rw [visit_eq] at bound
    omega
  · rintro ⟨C,pos,bound⟩
    refine ⟨C+1,by omega,?_⟩
    intro α _ t p hb hp keys shape
    specialize bound t p hb hp keys shape
    rw [visit_eq,(preorder_perm p).length_eq,←keys,←BinaryTree.num_nodes_eq_length_toKeyList,
        Nat.add_mul]
    omega

/-- Literal three-position patterns: the first key lies strictly between the latter two. -/
def Avoids213231 [LinearOrder α] (w : List α) : Prop :=
  ∀ a b c, [a,b,c].Sublist w → ¬((b<a ∧ a<c) ∨ (c<a ∧ a<b))

/-- Every first element is least or greatest in the remaining word. -/
inductive EndsWord [LinearOrder α] : List α → Prop
  | nil : EndsWord []
  | cons {x : α} {w} (side : (∀y∈w,x<y) ∨ (∀y∈w,y<x)) (tail : EndsWord w) : EndsWord (x::w)

theorem pair_subsequence {a b : α} {w : List α} (ne : a≠b) (ha : a∈w) (hb : b∈w) :
    [a,b].Sublist w ∨ [b,a].Sublist w := by
  induction w with
  | nil => simp at ha
  | cons x w ih =>
    rcases List.mem_cons.mp ha with rfl | hat
    · exact .inl (.cons_cons _ (List.singleton_sublist.mpr
        ((List.mem_cons.mp hb).resolve_left (Ne.symm ne))))
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr (.cons_cons _ (List.singleton_sublist.mpr hat))
    exact (ih hat hb).imp (.cons x) (.cons x)

theorem EndsWord.avoids [LinearOrder α] {w : List α} (h : EndsWord w) : Avoids213231 w := by
  induction h with
  | nil => intro a b c hs; cases hs
  | @cons x w side _ ih =>
    intro a b c hs
    cases hs with
    | cons _ sub => exact ih _ _ _ sub
    | cons_cons _ sub =>
      have hb : b∈w := sub.subset (by simp)
      have hc : c∈w := sub.subset (by simp)
      rcases side with lo | hi
      · have hb' := lo b hb
        have hc' := lo c hc
        intro bad
        rcases bad with h|h
        · exact (not_lt_of_gt hb') h.1
        · exact (not_lt_of_gt hc') h.1
      · have hb' := hi b hb
        have hc' := hi c hc
        intro bad
        rcases bad with h|h
        · exact (not_lt_of_gt hc') h.2
        · exact (not_lt_of_gt hb') h.2

theorem endsWord_of_avoids [LinearOrder α] {w : List α} (nd : w.Nodup) (h : Avoids213231 w) :
    EndsWord w := by
  induction w with
  | nil => exact .nil
  | cons x w ih =>
    have fresh := (List.nodup_cons.mp nd).1
    apply EndsWord.cons _ (ih (List.nodup_cons.mp nd).2 (fun a b c sub => h _ _ _ (.cons x sub)))
    by_cases low : ∀y∈w,x<y
    · exact .inl low
    · right
      simp only [not_forall] at low
      obtain ⟨a,ha,le⟩ := low
      have ax : a<x := lt_of_le_of_ne (le_of_not_gt le) (fun eq => fresh (eq ▸ ha))
      intro b hb
      by_contra nb
      have xb : x<b := lt_of_le_of_ne (le_of_not_gt nb) (fun eq => fresh (eq ▸ hb))
      rcases pair_subsequence (ne_of_lt (ax.trans xb)) ha hb with ab|ba
      · exact h _ _ _ (.cons_cons x ab) (.inl ⟨ax,xb⟩)
      · exact h _ _ _ (.cons_cons x ba) (.inr ⟨ax,xb⟩)

theorem PathShape.endsWord [LinearOrder α] {t : BinaryTree α} (h : PathShape t) (bst : t.IsBST) :
    EndsWord (preorder t) := by
  induction h with
  | empty => exact .nil
  | @left k l _ ih =>
    simp only [preorder,List.append_nil]
    apply EndsWord.cons (.inr ?_) (ih (BinaryTree.IsBST_left_of_IsBST bst))
    have sorted := (SplayTree.IsBST_iff_toKeyList_sorted _).1 bst
    simp [BinaryTree.toKeyList,List.pairwise_append] at sorted
    intro a ha
    exact sorted.2 a ((preorder_perm l).mem_iff.mp ha)
  | @right k r _ ih =>
    simp only [preorder,List.nil_append]
    apply EndsWord.cons (.inl ?_) (ih (BinaryTree.IsBST_right_of_IsBST bst))
    have sorted := (SplayTree.IsBST_iff_toKeyList_sorted _).1 bst
    simp [BinaryTree.toKeyList] at sorted
    intro a ha
    exact sorted.1 a ((preorder_perm r).mem_iff.mp ha)

theorem EndsWord.path [LinearOrder α] {w : List α} (h : EndsWord w) :
    ∃ t : BinaryTree α, t.IsBST ∧ PathShape t ∧ preorder t=w := by
  induction h with
  | nil => exact ⟨.nil,by simp [SplayTree.IsBST_iff_toKeyList_sorted,BinaryTree.toKeyList],.empty,rfl⟩
  | @cons x w side _ ih =>
    obtain ⟨t,bst,shape,rfl⟩ := ih
    have sorted := (SplayTree.IsBST_iff_toKeyList_sorted _).1 bst
    rcases side with lo | hi
    · refine ⟨.node x .nil t,?_,.right _ shape,by simp [preorder]⟩
      apply (SplayTree.IsBST_iff_toKeyList_sorted _).2
      simpa [BinaryTree.toKeyList] using List.pairwise_cons.mpr
        (And.intro (fun y hy => lo y ((preorder_perm t).mem_iff.mpr hy)) sorted)
    · refine ⟨.node x t .nil,?_,.left _ shape,by simp [preorder]⟩
      apply (SplayTree.IsBST_iff_toKeyList_sorted _).2
      simp [BinaryTree.toKeyList,List.pairwise_append,sorted]
      exact fun y hy => hi y ((preorder_perm t).mem_iff.mpr hy)

/-- Complete static PATH membership, on this very dictionary with its original names. -/
theorem path_iff_avoids [LinearOrder α] (initial : BinaryTree α) (bst : initial.IsBST)
    {w : List α} (dictionary : w.Perm initial.toKeyList) :
    (∃ t : BinaryTree α, t.IsBST ∧ PathShape t ∧ t.toKeyList=initial.toKeyList ∧ preorder t=w)
      ↔ Avoids213231 w := by
  constructor
  · rintro ⟨t,hb,shape,_,rfl⟩
    exact (shape.endsWord hb).avoids
  · intro avoid
    have sorted := (SplayTree.IsBST_iff_toKeyList_sorted _).1 bst
    have nd : initial.toKeyList.Nodup := sorted.imp (fun ht => ne_of_lt ht)
    obtain ⟨t,hb,shape,rfl⟩ := (endsWord_of_avoids (dictionary.nodup_iff.mpr nd) avoid).path
    refine ⟨t,hb,shape,?_,rfl⟩
    apply List.Perm.eq_of_pairwise (le:=fun (a b:α) => a≤b) (fun _ _ _ _ => le_antisymm)
      (((SplayTree.IsBST_iff_toKeyList_sorted _).1 hb).imp (fun h => h.le))
      (sorted.imp (fun h => h.le))
    exact (preorder_perm t).symm.trans dictionary

end SplayPath
