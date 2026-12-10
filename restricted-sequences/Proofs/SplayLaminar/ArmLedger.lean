import SplayLaminar.PassiveClip
import SplayLaminar.ProperArm
import Mathlib.Tactic

/-! Own, far and quiet native steps have one common finite ledger.
The decrease in live physical dictionary size pays all passive work at
once, including how many actual visits precede an own retained source. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayTraversal.Fringe SplayTraversal.Physical BinaryTree SplayTree Finset Classical
noncomputable section

def Ledger (s t : Tree) (v bill : Nat) : Prop :=
  ∃p f,History s t p f ∧ p+t.inorder.length  ≤  s.inorder.length+bill ∧
    v+t.inorder.length  ≤  s.inorder.length+2*f+bill

theorem ledger_quiet (a : Tree) : Ledger a a 0 0 := ⟨0,0,.nil _,by simp,by simp⟩

theorem contacts_vol (m : Matching) : (contacts m).length=m.volume := by
  induction m <;> simp_all [contacts,Matching.volume]

theorem ledger_far (m : Matching) : Ledger m.before m.after (contacts m).length (contacts m).length := by
  have step := History.next (Action.far m) (History.nil m.after)
  rw [contacts_vol]
  refine ⟨m.volume,0,by simpa using step,?_,?_⟩ <;> rw [m.after_keys] <;> omega

theorem size_uncut {D E S : Finset Nat} (small : E⊆D) (inside : S⊆D) :
    S.card+E.card  ≤  (S∩E).card+D.card := by
  have counted := card_sdiff_add_card_inter S E
  have sub : S\E⊆D\E := Finset.sdiff_subset_sdiff inside (subset_refl _)
  have size := card_le_card sub
  rw [card_sdiff_of_subset small] at size
  have weak := card_le_card small
  omega

theorem proper_clip_count {l x h : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (lx : l ≤ x) :
    (hitsIn l h T x).length+(clip x h T).inorder.length  ≤  (hitsIn x h T x).length+(clip l h T).inorder.length := by
  let names := T.toKeyList
  let hits := visited T x
  let D := (names.filter (inRange l h)).toFinset
  let E := (names.filter (inRange x h)).toFinset
  let A := (hits.filter (inRange l h)).toFinset
  let B := (hits.filter (inRange x h)).toFinset
  have sub : E⊆D := by
    intro y ym
    obtain ⟨old,inr⟩ := List.mem_filter.1 (List.mem_toFinset.1 ym)
    have ir : x ≤ y ∧ y ≤ h := of_decide_eq_true inr
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨old,decide_eq_true ⟨lx.trans ir.1,ir.2⟩⟩)
  have has : A⊆D := by
    intro y ym
    obtain ⟨vis,inr⟩ := List.mem_filter.1 (List.mem_toFinset.1 ym)
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 (visited_mem vis),inr⟩)
  have intersect : A∩E=B := by
    ext y
    simp only [A,B,E,mem_inter,List.mem_toFinset,List.mem_filter,inRange,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hit,_⟩,_,range⟩;exact ⟨hit,range⟩
    · rintro ⟨hit,low,hi⟩
      exact ⟨⟨hit,lx.trans low,hi⟩,mem_iff_mem_toKeyList.1 (visited_mem hit),low,hi⟩
  have count := size_uncut sub has
  rw [intersect] at count
  have rows : hits.Nodup := SplayLaminar.Preorder.hits_nodup T bst x
  have distinct : names.Nodup := ((IsBST_iff_toKeyList_sorted _).1 bst).imp (fun h=>Nat.ne_of_lt h)
  dsimp only [A,B,E,D] at count
  simp only [List.toFinset_card_of_nodup (distinct.filter _),List.toFinset_card_of_nodup (rows.filter _)] at count
  simpa only [hitsIn,clip_filter T bst,names,hits] using count

theorem own_ledger {lo x hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (inside : lo ≤ x)
    (m : NearMatch) (pre : m.before=clip x hi T) (post : m.after=clip (x+1) hi (splay T x))
    (comparison : (hitsIn x hi T x).length=2*m.pairs+m.singles+1) :
    Ledger (clip lo hi T) (clip (x+1) hi (splay T x)) (hitsIn lo hi T x).length m.singles := by
  obtain ⟨p,prior,inventory⟩ := retire_batch T bst (hi:=hi) inside
  have step:=History.next (Action.near m) (History.nil m.after)
  have st : History (clip x hi T) (clip (x+1) hi (splay T x)) (1+if m.pairs=0 then 0 else m.singles) m.pairs :=
    pre ▸ post ▸ (by simpa using step : History m.before m.after _ m.pairs)
  have line := prior.append st
  have size := congrArg List.length m.inorder
  rw [pre,post,List.length_cons] at size
  have counts := proper_clip_count T bst inside (h:=hi)
  refine ⟨_,_,line,?_,?_⟩
  · split_ifs <;> omega
  · omega

theorem ledger_le {s t : Tree} {v a b : Nat} (h : Ledger s t v a) (le : a ≤ b) : Ledger s t v b := by
  obtain ⟨p,f,r,tax,measured⟩ := h
  exact ⟨p,f,r,by omega,by omega⟩

theorem gather {n : Nat} (path : Fin (n+1)→Tree) (work bill : Fin n→Nat)
    (a b : Fin (n+1)) (ab : a ≤ b) (steps : ∀i∈during a b,Ledger (path i.castSucc) (path i.succ) (work i) (bill i)) :
    Ledger (path a) (path b) (∑i∈during a b,work i) (∑i∈during a b,bill i) := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl : a=0 := Fin.ext (by simpa using ab)
    simpa using ledger_quiet (path 0)
  | succ i ih =>
    by_cases eq : a=i.succ
    · subst a;simpa using ledger_quiet (path i.succ)
    have time : a < i.succ := lt_of_le_of_ne ab eq
    have prevTime : a ≤ i.castSucc := Nat.le_of_lt_succ (show a.val < i.val+1 from time)
    have grow := during_add prevTime
    have no : i∉during a i.castSucc := by simp
    obtain ⟨p,f,earlier,tax1,vol1⟩ := ih prevTime (fun j jm=>steps j (grow ▸ mem_insert_of_mem jm))
    obtain ⟨q,g,last,tax2,vol2⟩ := steps i (grow ▸ mem_insert_self _ _)
    rw [grow,sum_insert no,sum_insert no]
    exact ⟨_,_,earlier.append last,by omega,by omega⟩

theorem volume {C n : Nat} (bound : Summable C) (path : Fin (n+1)→Tree) (work bill : Fin n→Nat)
    (a b : Fin (n+1)) (ab : a ≤ b) (ord : (path a).Ordered)
    (steps : ∀i∈during a b,Ledger (path i.castSucc) (path i.succ) (work i) (bill i)) :
    (∑i∈during a b,work i) ≤ (16*C+1)*((path a).inorder.length+∑i∈during a b,bill i) + 16*C*(path a).inorder.length := by
  obtain ⟨p,f,run,tax,measured⟩ := gather path work bill a b ab steps
  have price := run.bound bound ord
  let B := ∑i∈during a b,bill i
  let N := (path a).inorder.length
  have pu : p ≤ N+B := Nat.le_trans (Nat.le_add_right _ _) tax
  have comparison := Nat.mul_le_mul_left (8*C) (Nat.add_le_add_left pu N)
  change f ≤ 8*C*(N+p) at price
  change (∑i∈during a b,work i)+_ ≤ N+2*f+B at measured
  change (∑i∈during a b,work i) ≤ (16*C+1)*(N+B)+16*C*N
  have simple : N+2*(8*C*(N+(N+B)))+B=(16*C+1)*(N+B)+16*C*N := by ring
  rw [←simple]
  omega

#print axioms own_ledger
#print axioms volume
end
end SplayLaminar.ArmWord
