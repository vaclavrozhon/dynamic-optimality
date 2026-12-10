import Splay.RootSwitch

/-! Root dates and exact birth/death intervals in an actual one-sided Splay history. -/
namespace DequeSplay
open Forest

def Op.Born (op : Op) (x : Nat) : Prop := op=.push x ∨ op=.pushMax x

theorem Op.Born.root {op : Op} {x : Nat} (h : op.Born x) : op.Root x :=
  h.elim Or.inl (fun h=>.inr (.inr h))

namespace Step

theorem keep_of_ne {t a op b x} (e : Step t a op b) (m : x∈a.labels) (ne : t≠x) :
    x∈b.labels := by
  cases e with
  | push | pushMax => simp [one,labels,m]
  | shift => simpa [one,labels,List.append_assoc] using m
  | pop kids rest =>
    simp only [labels,List.mem_cons] at m
    exact (by simpa using m.resolve_left (Ne.symm ne))

theorem origin {t a op b x} (e : Step t a op b) (m : x∈b.labels) :
    x∈a.labels ∨ op.Born x := by
  cases e with
  | push y s =>
    simp only [one,labels,List.append_nil,List.mem_cons] at m
    rcases m with rfl|m
    · exact .inr (.inl rfl)
    · exact .inl m
  | pushMax y s =>
    simp only [labels_append,one,labels,List.append_nil,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at m
    rcases m with m|rfl
    · exact .inl m
    · exact .inr (.inr rfl)
  | shift => exact .inl (by simpa [one,labels,List.append_assoc] using m)
  | pop => exact .inl (by simp [labels] at m ⊢; exact .inr m)

theorem born {t a op b x} (e : Step t a op b) (h : op.Born x) :
    t<x ∧ x∉a.labels ∧ x∈b.labels := by
  cases e with
  | push y s future small =>
    have eq : y=x := by simpa [Op.Born] using h
    subst x; exact ⟨future,fun m=>Nat.lt_irrefl _ (small _ m),by simp [one,labels]⟩
  | pushMax y s future big =>
    have eq : y=x := by simpa [Op.Born] using h
    subst x; exact ⟨future,fun m=>Nat.lt_irrefl _ (big _ m),by simp [one,labels]⟩
  | shift | pop => simp [Op.Born] at h

theorem min_born_lt {t a b x y} (s : Step t a (.push x) b) (m : y∈a.labels) : x<y := by
  cases s with
  | push _ _ _ small => exact small _ m

end Step
namespace Trace

/-- Times denote pre-operation states. The event at f has already happened at t. -/
def Tag (H : Trace) (t x f : Nat) : Prop :=
  f<t ∧ (H.op f).Root x ∧ ∀u, f<u → u<t → ¬(H.op u).Root x

theorem live_before_death (H : Trace) {t x} (v : t≤H.n) (m : x∈(H.atTime t).labels) : t≤x := by
  apply Nat.le_of_not_gt; intro old
  have hn := interval_induction (P:=fun j=>x∈(H.atTime j).labels) v m
    (fun j lo hi current=>(H.step j hi).keep_of_ne current (by omega))
  simp [H.finish,labels] at hn

theorem exists_birth (H : Trace) {t x} (v : t≤H.n) (m : x∈(H.atTime t).labels) :
    ∃b, b<t ∧ (H.op b).Born x := by
  induction t with
  | zero => simp [H.start,labels] at m
  | succ t ih =>
    rcases (H.step t (by omega)).origin m with m|b
    · obtain ⟨b,h,born⟩ := ih (by omega) m
      exact ⟨b,by omega,born⟩
    · exact ⟨t,by omega,b⟩

theorem birth_unique (H : Trace) {a b x} (va : a<H.n) (vb : b<H.n)
    (ba : (H.op a).Born x) (bb : (H.op b).Born x) : a=b := by
  have rule : ∀u v, u<H.n → v<H.n → (H.op u).Born x → (H.op v).Born x → ¬u<v := by
    intro u v hu hv bu bv lt
    have first := (H.step u hu).born bu
    have last := (H.step v hv).born bv
    exact last.2.1 (H.survives_until (by omega : u+1≤v) (by omega) first.2.2 (by omega))
  have := rule a b va vb ba bb; have := rule b a vb va bb ba; omega

theorem tag_after (H : Trace) {x i j} (ij : i<j) (hit : (H.op i).Root x) :
    ∃f, i≤f ∧ H.Tag j x f := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases atEnd : (H.op j).Root x
    · exact ⟨j,by omega,by omega,atEnd,fun u l r=>by omega⟩
    · have lt : i<j := by
        apply Nat.lt_of_le_of_ne (by omega)
        rintro rfl; exact atEnd hit
      obtain ⟨f,lo,proper,hf,no⟩ := ih lt
      refine ⟨f,lo,by omega,hf,?_⟩
      intro u hfu hu
      by_cases eq : u=j
      · simpa [eq] using atEnd
      · exact no _ hfu (by omega)

theorem tag_exists (H : Trace) {x t} (v : t≤H.n) (m : x∈(H.atTime t).labels) :
    ∃f, H.Tag t x f := by
  obtain ⟨b,hb,e⟩ := H.exists_birth v m
  obtain ⟨f,_,tag⟩ := H.tag_after hb e.root
  exact ⟨f,tag⟩

theorem tag_unique (H : Trace) {t x f g} (hf : H.Tag t x f) (hg : H.Tag t x g) : f=g := by
  obtain ⟨ft,hitf,nf⟩ := hf; obtain ⟨gt,hitg,ng⟩ := hg
  have h1 : ¬f<g := fun lt=>nf g lt gt hitg
  have h2 : ¬g<f := fun lt=>ng f lt ft hitf
  omega

/-- On the true near spine, the larger root has a later tag, supplied by an
individual far operation (including a maximum admission). -/
theorem increasing_tags (H : Trace) {t p x a f} (v : t≤H.n) (px : p<x)
    (pRoot : p∈(H.atTime t).roots) (xRoot : x∈(H.atTime t).roots)
    (ha : H.Tag t p a) (hf : H.Tag t x f) : a<f ∧ (H.op f).Far x := by
  have pt := H.live_before_death v (root_mem pRoot)
  obtain ⟨at',ea,_⟩ := ha
  have globalP := (H.step a (by omega)).root_after ea
  obtain ⟨g,lo,hi,far⟩ := H.global_witness (by omega : a+1≤t) v globalP pt px xRoot
  obtain ⟨ft,ef,no⟩ := hf
  have gf : g≤f := Nat.le_of_not_gt (fun h=>no _ h hi (.inr far))
  have pl := H.survives_until (by omega : a+1≤f) (by omega) (global_live globalP) (by omega)
  refine ⟨by omega,?_⟩
  rcases ef with ep|far
  · have e := H.step f (by omega)
    rw [ep] at e
    have := e.min_born_lt pl
    omega
  · exact far

end Trace
end DequeSplay

