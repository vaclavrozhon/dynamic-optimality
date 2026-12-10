import Splay.RelaxedPathReduction

/-! The two fixed arms of static path search pay their own pop matchings.
The two right-spine depths are retained in the row inequality until the
actual whole word has ended. -/
namespace DequeSplay.StaticPath
open Relaxed RootPreparation

inductive Ledger (q C : Nat) : Tree→Tree→Nat→Nat→Prop
  | nil : Ledger q C .nil .nil 0 0
  | cons {l l' r r' : Tree} {f g v n w : Nat} :
      Relaxed.Row q l l' f → Relaxed.Row q r r' g →
      v+2*(rightDepth l'+rightDepth r')≤2*(f+g)+2*(rightDepth l+rightDepth r)+C →
      Ledger q C l' r' n w → Ledger q C l r (n+1) (v+w)

theorem Ledger.histories {q C l r n visits} (h : Ledger q C l r n visits) :
    ∃f g,Relaxed.History q l .nil n f ∧ Relaxed.History q r .nil n g ∧
      visits≤2*(f+g)+2*(rightDepth l+rightDepth r)+C*n := by
  induction h with
  | nil=>exact ⟨0,0,.nil _,.nil _,Nat.zero_le _⟩
  | cons left right bill _ ih=>
    obtain ⟨f,g,tl,tr,rem⟩:=ih
    refine ⟨_,_,.cons left tl,.cons right tr,?_⟩
    simp only [Nat.mul_add,Nat.mul_one] at *;omega

theorem Ledger.to_traces {q C l r n visits} (h : Ledger q C l r n visits)
    (ol : l.Ordered) (orr : r.Ordered) (pos : 1≤q) :
    ∃L R : Relaxed.Trace q,
      L.n+R.n≤10*(l.inorder.length+r.inorder.length)+2*(4*q+10)*n ∧
      visits≤2*(L.cost+R.cost)+2*(l.inorder.length+r.inorder.length)+C*n ∧
      (∀t<L.n,∀x,L.op t≠.pushMax x) ∧ (∀t<R.n,∀x,R.op t≠.pushMax x) := by
  obtain ⟨f,g,sl,sr,bill⟩:=h.histories
  obtain ⟨L,ln,lp,lm⟩:=sl.to_trace ol pos
  obtain ⟨R,rn,rp,rm⟩:=sr.to_trace orr pos
  refine ⟨L,R,?_,?_,lm,rm⟩
  · rw [Nat.mul_assoc];omega
  · have := depth_le l;have := depth_le r;omega

end DequeSplay.StaticPath
