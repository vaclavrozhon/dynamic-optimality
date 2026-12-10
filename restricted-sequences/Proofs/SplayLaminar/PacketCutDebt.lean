import SplayLaminar.PacketRetirement
import SplayTraversal.FringeSingleSpan

namespace SplayLaminar.Packet.Retirement
open DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.RightCompiler SplayLaminar.Arm.Capped
open SplayTraversal.Physical.GapHolder SplayTraversal.Fringe SplayTraversal.Physical
open SplayTree BinaryTree Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private def charged (f : Nat→Nat) (S : Finset Nat) (p : Option Nat) (t : Tree) (y : Nat) :=
  decide (liable f S (y,smaller y p t))

def debts (f : Nat→Nat) (S : Finset Nat) (p : Option Nat) (t : Tree) :=
  (t.inorder.filter (charged f S p t)).toFinset

theorem debt_mem {f : Nat→Nat} {S : Finset Nat} {p : Option Nat} {t : Tree} {y : Nat} :
    y∈debts f S p t ↔ y∈t.inorder ∧ liable f S (y,smaller y p t) := by
  simp [debts,charged]

private theorem card_names (f : Nat→Nat) (S : Finset Nat) (t : Tree) (ord:t.Ordered) (p : Option Nat) :
    mass f S (holders p t)=(t.inorder.filter (charged f S p t)).length := by
  induction t generalizing p with
  | nil=>rfl
  | node x l r il ir=>
    obtain ⟨ol,orr,lt,rt⟩:=node_bounds ord
    have eqL : l.inorder.filter (charged f S p (.node x l r))=l.inorder.filter (charged f S p l) := by
      apply List.filter_congr
      intro y seen;have yx:=lt y seen;simp [charged,smaller,yx,yx.ne]
    have eqR : r.inorder.filter (charged f S p (.node x l r))=r.inorder.filter (charged f S (some x) r) := by
      apply List.filter_congr
      intro y seen;have xy:=rt y seen;simp [charged,smaller,xy.ne',not_lt_of_ge xy.le]
    have fact:charged f S p (.node x l r) x=decide (liable f S (x,p)):=by simp [charged,smaller]
    simp only [Tree.inorder,List.filter_append,List.length_append,holders,mass_add,mass_single,
      List.filter_cons,fact,eqL]
    by_cases e:liable f S (x,p) <;> simp [e,eqR,il ol p,ir orr (some x)] <;> omega

theorem mass_debts (f : Nat→Nat) (S : Finset Nat) (p : Option Nat) (t : Tree) (ord:t.Ordered) :
    mass f S (holders p t)=(debts f S p t).card := by
  rw [card_names f S t ord p,debts,List.toFinset_card_of_nodup ((ord.imp (fun h=>Nat.ne_of_lt h)).filter _)]

private theorem clip_mem {T : BinaryTree Nat} {l h y : Nat} (bst : T.IsBST) :
    y∈(clip l h T).inorder ↔ y∈T ∧ l≤y ∧ y≤h := by
  rw [clip_filter _ bst]
  simp [inRange,mem_iff_mem_toKeyList]

private theorem real_owner {lo hi a : Nat} {p : Option Nat} (h : keep lo hi p=some a) :
    p=some a ∧ lo≤a ∧ a≤hi := by
  cases p with
  | none=>simp [keep] at h
  | some q=>simpa [keep] using h

/-- Each selected target truly still present above the cut and whose old
unselected holder is removed charges a separate disappearing liability. -/
theorem cut_budget {T : BinaryTree Nat} (bst : T.IsBST) (f : Nat→Nat) (S E : Finset Nat)
    (lo x hi : Nat) (lx : lo≤x)
    (sites : ∀y∈E,y∈T ∧ x≤y ∧ y≤hi ∧ y∈S ∧
      ∃p,whereLower y none T=some p ∧ lo≤p ∧ p<x ∧ p∉S ∧ f p≠f y) :
    E.card + mass f S (holders none (clip x hi T)) ≤ mass f S (holders none (clip lo hi T)) := by
  let A:=debts f S none (clip lo hi T)
  let B:=debts f S none (clip x hi T)
  have keepB : B ⊆ A := by
    intro y ym
    obtain ⟨cur,sel,p,old,missing,diff⟩:=debt_mem.1 ym
    obtain ⟨live,xy,yh⟩:=(clip_mem bst).1 cur
    have same:=clip_holder bst xy yh none (by simp)
    change smaller y none (clip x hi T)=_ at same
    have witness:=real_owner (same.symm.trans old)
    have own:=clip_preserves_interior bst (lx.trans xy) yh (lx.trans witness.2.1) witness.2.2 witness.1
    exact debt_mem.2 ⟨(clip_mem bst).2 ⟨live,lx.trans xy,yh⟩,sel,p,own,missing,diff⟩
  have gone (y : Nat) (ye:y∈E) : y∈A ∧ y∉B := by
    obtain ⟨live,xy,yh,sel,p,old,lp,px,unselected,diff⟩:=sites y ye
    have pre:=clip_preserves_interior bst (lx.trans xy) yh lp (px.le.trans (xy.trans yh)) old
    refine ⟨debt_mem.2 ⟨(clip_mem bst).2 ⟨live,lx.trans xy,yh⟩,sel,p,pre,unselected,diff⟩,?_⟩
    intro remains
    obtain ⟨_,_,q,post,_,_⟩:=debt_mem.1 remains
    have same:=clip_holder bst xy yh none (by simp)
    change smaller y none (clip x hi T)=_ at same
    rw [old] at same
    change smaller y none (clip x hi T)=some q at post
    have bad:=real_owner (same.symm.trans post)
    have eq:p=q:=Option.some.inj bad.1
    omega
  have both:E∪B⊆A:=by intro y hm;exact (mem_union.1 hm).elim (fun he=>(gone y he).1) (fun hb=>keepB hb)
  have sep:Disjoint E B:=Finset.disjoint_left.2 (by intro y ye yb;exact (gone y ye).2 yb)
  have tariff:=card_le_card both
  rw [Finset.card_union_of_disjoint sep] at tariff
  simpa only [A,B,←mass_debts _ _ _ _ (clip_order _ _ _ bst)] using tariff

end
end SplayLaminar.Packet.Retirement
#print axioms SplayLaminar.Packet.Retirement.cut_budget
