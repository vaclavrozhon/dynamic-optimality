import SplayTraversal.LossConeGeometry

/-! Two previous rows straddling a future name force an actual win in
their closed date interval. This uses the literal first later contact;
donor directions and the global request order are unrestricted. -/
namespace SplayTraversal.Physical.Transfer
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A distinct true cohit cannot belong to the post-Splay subtree
of a key that missed or suffered a same-direction loss. -/
theorem no_win_after_excludes {T:BinaryTree Nat} {x y z:Nat} (bst:T.IsBST) (has:x∈T)
    (ym:y∈T) (cohit:z∈visited T x) (distinct:z≠y)
    (noWin:y∈visited T x→y∈Date.losses (descend T x).2) : z∉cone (splay T x) y:=by
  intro after_
  have before_:=cone_shrinks bst has ym noWin z after_
  have actual:=(reach_cone bst has ym cohit before_).1
  exact loss_excludes_cohit bst has (noWin actual) cohit distinct after_

theorem loss_bracket {n:Nat} (T:BinaryTree Nat) (w:Fin n→Nat) (bst:T.IsBST) (has:∀i,w i∈T)
    {a y b:Nat} {g d k:Fin n} (ay:a < y) (yb:y < b)
    (left:a∈visited (splaySeq T w g.castSucc) (w g))
    (right:b∈visited (splaySeq T w d.castSucc) (w d))
    (late:max g d < k) (seen:y∈visited (splaySeq T w k.castSucc) (w k))
    (exterior:∀j:Fin n,max g d < j→j ≤ k→y∈visited (splaySeq T w j.castSucc) (w j)→w j < a ∨ b < w j) :
    ∃i:Fin n,min g d ≤ i ∧ i ≤ max g d ∧ y∈visited (splaySeq T w i.castSucc) (w i) ∧
       y∉Date.losses (descend (splaySeq T w i.castSucc) (w i)).2 := by
  let ts:=splaySeq T w
  let hit:=fun i:Fin n=>y∈visited (ts i.castSucc) (w i)
  let next:=univ.filter (fun j:Fin n=>max g d < j ∧ j ≤ k ∧ hit j)
  have kn:k∈next:=mem_filter.2 ⟨mem_univ _,late,le_rfl,seen⟩
  have non:next.Nonempty:=⟨k,kn⟩
  let h:=next.min' non
  obtain ⟨mh,hk,hh⟩:=(mem_filter.1 (show h∈next from min'_mem _ _)).2
  have newer:=exterior h mh hk hh
  have absent (i:Fin n) (mi:max g d < i) (ih:i < h) : ¬hit i:=by
    intro yes
    exact ih.not_ge (min'_le _ _ (mem_filter.2 ⟨mem_univ _,mi,ih.le.trans hk,yes⟩))
  have original:y∈T:=by
    rw [mem_iff_mem_toKeyList,←seq_keys T w k.castSucc,←mem_iff_mem_toKeyList]
    exact visited_mem seen
  have live (s:Fin (n+1)):y∈ts s:=seq_member original _ _
  have qmem (s:Fin (n+1)):w h∈ts s:=seq_member (has h) _ _
  by_contra fail
  push Not at fail
  have noWin {i:Fin n} (start:min g d ≤ i) (end_:i < h)
      (touched:hit i): y∈Date.losses (descend (ts i.castSucc) (w i)).2:=by
    by_cases same:i ≤ max g d
    · exact fail i start same touched
    · exact (absent i (lt_of_not_ge same) end_ touched).elim
  let hasQ:=fun s:Fin (n+1)=>w h∈cone (ts s) y
  have carry:Antitone (fun s:Fin (n+1)=>s ≤ h.castSucc ∧ ((min g d).castSucc ≤ s → hasQ s)):=by
    apply Fin.antitone_iff_succ_le.2
    intro i later
    have time:i.castSucc ≤ i.succ:=Nat.le_succ _
    refine ⟨time.trans later.1,?_⟩
    intro low
    have hi:i < h:=later.1
    have prior:=later.2 (low.trans time)
    change w h∈cone (splaySeq T w i.succ) y at prior
    rw [splaySeq_succ] at prior
    exact cone_shrinks (seq_bst bst _ _) (seq_member (has i) _ _) (live i.castSucc)
      (noWin low hi) _ prior
  have atH:hasQ h.castSucc:=(cone_hit (seq_bst bst _ _) (qmem _) (live _)).1 hh
  have after_ {i:Fin n} (low:min g d ≤ i) (high:i ≤ max g d):hasQ i.succ:=by
    have lim:i.succ ≤ h.castSucc:=high.trans_lt mh
    have lo:(min g d).castSucc ≤ i.succ:=Nat.le_trans low (Nat.le_succ _)
    exact (carry lim ⟨le_rfl,fun _=>atH⟩).2 lo
  have force {i:Fin n} {z:Nat} (low:min g d ≤ i) (high:i ≤ max g d)
      (contact:z∈visited (ts i.castSucc) (w i)) (distinct:z≠y)
      (between:min y (w h) ≤ z ∧ z ≤ max y (w h)):False:=by
    have before_:=after_ low high
    have zlive:z∈ts i.succ:=by
      change z∈splaySeq T w i.succ
      rw [splaySeq_succ]
      exact Date.next_member.2 (visited_mem contact)
    have inside:=cone_convex (seq_bst bst w i.succ) (live _) before_ zlive between.1 between.2
    rw [splaySeq_succ] at inside
    exact no_win_after_excludes (seq_bst bst _ _) (seq_member (has i) _ _) (live _)
      contact distinct (noWin low (high.trans_lt mh)) inside
  rcases newer with below|above
  · exact force (min_le_left ..) (le_max_left ..) left ay.ne (by omega)
  · exact force (min_le_right ..) (le_max_right ..) right yb.ne' (by omega)

end
end SplayTraversal.Physical.Transfer
#print axioms SplayTraversal.Physical.Transfer.loss_bracket
