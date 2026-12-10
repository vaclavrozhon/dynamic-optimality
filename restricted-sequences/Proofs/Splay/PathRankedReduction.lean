import Splay.PathChronology

/-! A complete path permutation on a fixed rank dictionary, executed by ordinary
unmodified splay, reduces to two bounded-gap one-sided executions. -/
namespace DequeSplay.StaticPath
open SplaySearch SplayTree Relaxed

private theorem below_sublist (cut : Nat) (t : Tree) : (below cut t).inorder.Sublist t.inorder := by
  induction t with
  | nil => rfl
  | node k l r il ir =>
    by_cases low:k≤cut
    · simp only [below,low,↓reduceIte,Tree.inorder]
      exact il.append (.cons_cons k ir)
    · simp only [below,low,↓reduceIte,Tree.inorder]
      exact il.trans (List.sublist_append_left ..)

private theorem arm_sizes (cut : Nat) (f : Nat→Nat) (t : Tree) :
    (below cut t).inorder.length+(aboveFlip cut f t).inorder.length≤t.inorder.length := by
  induction t with
  | nil => rfl
  | node k l r il ir =>
    by_cases low:k≤cut
    · have ll:=(below_sublist cut l).length_le
      simp [below,aboveFlip,low,Tree.inorder];omega
    · have rl : (aboveFlip cut f r).inorder.length≤r.inorder.length := by omega
      simp [below,aboveFlip,low,Tree.inorder];omega

theorem ranked_reduction (T : BinaryTree Nat) (bst : T.IsBST) (w : List (End×Nat))
    (peels : Peel T.toKeyList w) (full : w.length=T.toKeyList.length)
    (ranks : T.toKeyList=List.range' 1 T.toKeyList.length) :
    ∃L R : Relaxed.Trace 4, L.n+R.n≤62*T.toKeyList.length ∧
      visits T w≤2*(L.cost+R.cost)+12*T.toKeyList.length ∧
      (∀t<L.n,∀x,L.op t≠.pushMax x) ∧ (∀t<R.n,∀x,R.op t≠.pushMax x) := by
  let n:=T.toKeyList.length
  let N:=n+1
  let cut:=countLeft w
  have cn : cut<N := by have h:=countLeft_le w; change countLeft w<T.toKeyList.length+1;omega
  have bounded : ∀k∈T,k≤N := by
    intro k hit
    have listed:=BinaryTree.mem_iff_mem_toKeyList.mp hit
    rw [ranks] at listed
    obtain ⟨i,small,eq⟩:=List.mem_range'.mp listed
    simp at eq
    dsimp [N,n];omega
  have rows:=chronological (N:=N) (cut:=cut) cn (initial_run T bst peels) 1 (by decide)
    ranks full (by simp [cut]) bounded
  let P:=clip 1 n T
  have endRank : 1+T.toKeyList.length-1=n := by dsimp [n];omega
  rw [endRank] at rows
  have high : n≤N:=Nat.le_succ _
  have positive : 1≤N:=by dsimp [N];omega
  have front:=clip_reflect T bounded positive high
  have flip:=flip_cuts cn P (clip_bounded T bounded)
  have Ol : (below cut P).Ordered := ((clip_order 1 n T bst)).sublist (below_sublist cut P)
  have Or : (aboveFlip cut (N-·) P).Ordered := by
    rw [←flip.1]
    change (below (N-1-cut) (reflect N (clip 1 n T))).Ordered
    rw [←front]
    exact ((clip_order _ _ _ (inv_bst bst bounded))).sublist (below_sublist ..)
  obtain ⟨L,R,cost,vis,noL,noR⟩:=rows.to_traces Ol Or (by decide)
  have size:=arm_sizes cut (N-·) P
  have size0: P.inorder.length≤T.toKeyList.length:=(clip_sublist 1 n T).length_le
  change L.n+R.n ≤10*((below cut P).inorder.length+(aboveFlip cut (N-·) P).inorder.length)+2*(4*4+10)*w.length at cost
  change visits T w≤2*(L.cost+R.cost)+2*((below cut P).inorder.length+(aboveFlip cut (N-·) P).inorder.length)+10*w.length at vis
  exact ⟨L,R,by omega,by omega,noL,noR⟩

end DequeSplay.StaticPath
