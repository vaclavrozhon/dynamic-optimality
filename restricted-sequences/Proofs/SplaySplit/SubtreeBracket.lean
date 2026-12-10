import SplayTraversal.LossBracket

/-! The physical two-row winning bracket for a sequence that may retain
only a complete subtree after each Splay. Both queried split daughters
fit this interface separately. The statement concerns literal bottom-up
paths and losers, and does not replace splits by ordinary searches. -/
namespace SplaySplit
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Physical.Transfer Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem whole_trans {A B C : BinaryTree Nat}
    (ab : WholeSubtree A B) (bc : WholeSubtree B C) : WholeSubtree A C := by
  induction bc with
  | root => exact ab
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- Retaining a whole subtree does not change the cone of any retained key. -/
theorem retained_cone {T U : BinaryTree Nat} {y : Nat}
    (bst : T.IsBST) (sub : WholeSubtree U T) (ym : y∈U) : cone U y=cone T y := by
  obtain ⟨l,r,branch⟩:=exists_original_branch ym
  exact (Date.focus_eq (subtree_bst bst sub) branch).trans
    (Date.focus_eq bst (whole_trans branch sub)).symm

variable {n : Nat} (trees : Fin (n+1) → BinaryTree Nat) (w : Fin n → Nat)
    (bst : ∀s,(trees s).IsBST) (has : ∀i,w i∈trees i.castSucc)
    (step : ∀i,WholeSubtree (trees i.succ) (splay (trees i.castSucc) (w i)))

include step in
private theorem keys_antitone (z : Nat) : Antitone (fun s => z ∈ trees s) := by
  apply Fin.antitone_iff_succ_le.2
  intro i inside
  exact Date.next_member.1 ((step i).key_mem inside)

include bst has step in
/-- A two-row winning bracket persists when each step may keep only one
actual post-Splay subtree. No assumption on the request permutation is used. -/
theorem subtree_bracket {a y b : Nat} {g d k : Fin n} (ay : a < y) (yb : y < b)
    (left : a ∈ visited (trees g.castSucc) (w g))
    (right : b ∈ visited (trees d.castSucc) (w d))
    (late : max g d < k) (seen : y ∈ visited (trees k.castSucc) (w k))
    (exterior : ∀ j : Fin n, max g d < j → j  ≤  k →
      y ∈ visited (trees j.castSucc) (w j) → w j < a ∨ b < w j) :
    ∃ i : Fin n, min g d  ≤  i ∧ i  ≤  max g d ∧
      y ∈ visited (trees i.castSucc) (w i) ∧
      y ∉ Date.losses (descend (trees i.castSucc) (w i)).2 := by
  let hit:=fun i:Fin n=>y∈visited (trees i.castSucc) (w i)
  let later:=univ.filter (fun j:Fin n=>max g d < j ∧ j ≤ k ∧ hit j)
  have kn:k∈later:=mem_filter.2 ⟨mem_univ _,late,le_rfl,seen⟩
  have non:later.Nonempty:=⟨k,kn⟩
  let h:=later.min' non
  obtain ⟨mh,hk,hh⟩:=(mem_filter.1 (show h∈later from min'_mem _ _)).2
  have newer:=exterior h mh hk hh
  have absent (i:Fin n) (mi:max g d < i) (ih:i < h) : ¬hit i:=by
    intro yes
    exact ih.not_ge (min'_le _ _ (mem_filter.2 ⟨mem_univ _,mi,ih.le.trans hk,yes⟩))
  have live (s:Fin (n+1)) (sk:s ≤ k.castSucc) : y∈trees s:=
    keys_antitone trees w step y sk (visited_mem seen)
  by_contra fail
  push Not at fail
  have noWin {i:Fin n} (start:min g d ≤ i) (end_:i < h) (touched:hit i) :
      y∈Date.losses (descend (trees i.castSucc) (w i)).2:=by
    by_cases same:i ≤ max g d
    · exact fail i start same touched
    · exact (absent i (lt_of_not_ge same) end_ touched).elim
  let hasQ:=fun s:Fin (n+1)=>w h∈cone (trees s) y
  have carry:Antitone (fun s:Fin (n+1)=>s ≤ h.castSucc ∧ ((min g d).castSucc ≤ s→hasQ s)):=by
    apply Fin.antitone_iff_succ_le.2
    intro i later_
    have time:i.castSucc ≤ i.succ:=Nat.le_succ _
    refine ⟨time.trans later_.1,?_⟩
    intro low
    have hi:i < h:=later_.1
    have prior:=later_.2 (low.trans time)
    have yi:y∈trees i.castSucc:=live _ ((time.trans later_.1).trans hk)
    have yn:y∈trees i.succ:=live _ (later_.1.trans hk)
    change w h∈cone (trees i.succ) y at prior
    rw [retained_cone (IsBST_splay _ _ (bst i.castSucc)) (step i) yn] at prior
    exact cone_shrinks (bst i.castSucc) (has i) yi (noWin low hi) _ prior
  have yh:y∈trees h.castSucc:=live _ hk
  have atH:hasQ h.castSucc:=(cone_hit (bst h.castSucc) (has h) yh).1 hh
  have after_ {i:Fin n} (low:min g d ≤ i) (high:i ≤ max g d) :
      w h∈cone (splay (trees i.castSucc) (w i)) y:=by
    have lim:i.succ ≤ h.castSucc:=high.trans_lt mh
    have lo:(min g d).castSucc ≤ i.succ:=Nat.le_trans low (Nat.le_succ _)
    have here:hasQ i.succ:=(carry lim ⟨le_rfl,fun _=>atH⟩).2 lo
    have yn:y∈trees i.succ:=live _ (lim.trans hk)
    exact (retained_cone (IsBST_splay _ _ (bst i.castSucc)) (step i) yn) ▸ here
  have force {i:Fin n} {z:Nat} (low:min g d ≤ i) (high:i ≤ max g d)
      (contact:z∈visited (trees i.castSucc) (w i)) (distinct:z≠y)
      (between:min y (w h) ≤ z ∧ z ≤ max y (w h)):False:=by
    have yi:y∈trees i.castSucc:=live _ (show i ≤ k from high.trans late.le)
    have ypost:y∈splay (trees i.castSucc) (w i):=Date.next_member.2 yi
    have zpost:z∈splay (trees i.castSucc) (w i):=Date.next_member.2 (visited_mem contact)
    have inside:=cone_convex (IsBST_splay _ _ (bst i.castSucc)) ypost
      (after_ low high) zpost between.1 between.2
    exact no_win_after_excludes (bst i.castSucc) (has i) yi contact distinct
      (noWin low (high.trans_lt mh)) inside
  rcases newer with below|above
  · exact force (min_le_left ..) (le_max_left ..) left ay.ne (by omega)
  · exact force (min_le_right ..) (le_max_right ..) right yb.ne' (by omega)

end
end SplaySplit
#print axioms SplaySplit.retained_cone
#print axioms SplaySplit.subtree_bracket
