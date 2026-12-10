import Splay.RelaxedLinear
import Splay.RelaxedClock
import Splay.RootPreparation

/-! Each exceptional near row may choose any matching. An intervening segment
is prepared from its actual initial BST and drained in increasing order. The
tariff depends on the live sizes at precisely the rows exceeding the cutoff. -/
namespace DequeSplay.Relaxed
open DequeSplay.Tree

/-- Ordinary native events are always admissible at any positive cutoff.
Explicit near matchings record the true number of singleton positions. -/
def Event.defects : Event → Nat
  | .native .. => 0
  | .near m => m.singles

theorem Event.at_cutoff {q K : Nat} {e : Event} (real : e.Legal q) (pos : 1≤K)
    (few : e.defects≤K) : e.Legal K := by
  cases e with
  | native t op => exact ⟨pos,real.2⟩
  | near m => exact few

theorem Event.exception_size {K : Nat} {e : Event} (bad : K<e.defects) :
    e.links.length ≤ e.before.inorder.length ∧ e.after.inorder.length≤e.before.inorder.length := by
  cases e with
  | native t op => simp [defects] at bad
  | near m =>
    have count : m.pairs ≤ m.before.inorder.length := by
      clear bad
      induction m <;> simp_all [NearMatch.pairs,NearMatch.before,inorder] <;> omega
    change m.spine.links.length ≤ m.before.inorder.length ∧ m.after.inorder.length ≤ m.before.inorder.length
    exact ⟨by simpa using count,by rw [m.inorder];simp⟩

private theorem drain (t : Tree) : NativeRun t (t.inorder.map Op.pop) .nil := by
  generalize inv : t.inorder=xs
  induction xs generalizing t with
  | nil =>
    cases t with
    | nil => exact .nil _
    | node a A B => simp [inorder] at inv
  | cons x xs ih =>
    have first : t.minKey=some x := by rw [minKey_inorder,inv];rfl
    have tail : t.pop.inorder=xs := List.cons.inj ((min_pop_inorder first).symm.trans inv) |>.2
    exact .cons (.pop first) (ih _ tail)

theorem Run.finish_ordered {q s w t} (h : Run q s w t) (ord : s.Ordered) : t.Ordered := by
  induction h with
  | nil => exact ord
  | cons step _ ih => exact ih (Event.ordered step ord)

private theorem segment {K C : Nat} (pos : 1≤K) (linear : ∀H:Trace K,H.cost≤C*H.n)
    {s t w} (h : Run K s w t) (ord : s.Ordered) :
    fees w ≤ C*(w.length+2*s.inorder.length+t.inorder.length) := by
  obtain ⟨op,prep,_,_,size⟩:=RootPreparation.exists_run s ord
  obtain ⟨pre,start,po,_⟩:=of_native pos prep
  obtain ⟨post,finish,pq,_⟩:=of_native pos (drain t)
  obtain ⟨H,len,cost⟩:=((start.append h).append finish).dated
  have preLen:=congrArg List.length po
  have postLen:=congrArg List.length pq
  simp only [List.length_map] at preLen postLen
  have paid:=linear H
  rw [cost,len,fees_append,fees_append,List.length_append,List.length_append] at paid
  have budget:=Nat.mul_le_mul_left C
    (show pre.length+w.length+post.length≤w.length+2*s.inorder.length+t.inorder.length by omega)
  omega

/-- Sum of the actual live sizes on exceptional rows. -/
def tailMass (K : Nat) (w : List Event) : Nat :=
  (w.map (fun e=>if K<e.defects then e.before.inorder.length else 0)).sum

@[simp] theorem tailMass_nil (K : Nat) : tailMass K []=0 := rfl
@[simp] theorem tailMass_cons (K) (e : Event) (w) :
    tailMass K (e::w)=(if K<e.defects then e.before.inorder.length else 0)+tailMass K w := rfl
@[simp] theorem tailMass_append (K) (a b : List Event) : tailMass K (a++b)=tailMass K a+tailMass K b := by
  simp [tailMass]

private theorem first_exception {q s t w} (run : Run q s w t) (K : Nat) (pos : 1≤K) :
    Run K s w t ∨ ∃pre e post,w=pre++e::post ∧ Run K s pre e.before ∧ K<e.defects ∧
      e.Legal q ∧ Run q e.after post t := by
  induction run with
  | nil t => exact .inl (.nil _)
  | @cons e w u st rest ih =>
    by_cases bad : K<e.defects
    · exact .inr ⟨[],e,w,rfl,.nil _,bad,st,rest⟩
    have fair:=e.at_cutoff st pos (by omega)
    rcases ih with ok|⟨pre,split,post,eq,good,large,actual,suffix⟩
    · exact .inl (.cons fair ok)
    · exact .inr ⟨e::pre,split,post,by simp [eq],.cons fair good,large,actual,suffix⟩

private theorem account {K C : Nat} (pos : 1≤K) (one : 1≤C)
    (linear : ∀H:Trace K,H.cost≤C*H.n) {q : Nat} (n : Nat) :
    ∀{s t : Tree} {w : List Event},w.length=n → Run q s w t → s.Ordered →
      fees w≤C*(w.length+2*s.inorder.length+t.inorder.length+4*tailMass K w) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t w eq run ord
    rcases first_exception run K pos with pure|⟨pre,e,post,cut,first,bad,did,last⟩
    · exact (segment pos linear pure ord).trans (Nat.mul_le_mul_left _ (by omega))
    subst w
    have suffix:=ih post.length (by simp at eq;omega) rfl last (Event.ordered did (first.finish_ordered ord))
    have before:=segment pos linear first ord
    have hit:=e.exception_size bad
    have direct:=Nat.mul_le_mul_right e.before.inorder.length one
    change 1*e.before.inorder.length≤C*e.before.inorder.length at direct
    have restSmall:=Nat.mul_le_mul_left (2*C) hit.2
    rw [fees_append,tailMass_append,tailMass_cons,ite_eq_left bad,List.length_append,List.length_cons]
    have unit : fees (e::post)=e.links.length+fees post := rfl
    rw [unit]
    nlinarith only [suffix,before,hit.1,direct,restSmall,Nat.zero_le (C*tailMass K pre),
      Nat.zero_le C]

/-- An arbitrary legally matched history has linear cost plus the live sizes
at the rows exceeding any fixed cutoff, with a uniform constant for all other
rows and no bound on the maximum number of omitted positions. -/
theorem tail_sensitive_linear (K : Nat) (pos : 1≤K) : ∃C:Nat,∀{q s t w},
    Run q s w t → s.Ordered →
    fees w≤C*(w.length+2*s.inorder.length+t.inorder.length+4*tailMass K w) := by
  obtain ⟨C,linear⟩:=Trace.bounded_matching_linear K
  refine ⟨C+1,fun run ord=>account pos (by omega) (fun H=>(linear H).trans ?_) _ rfl run ord⟩
  exact Nat.mul_le_mul_right _ (by omega)

end DequeSplay.Relaxed
