import SplayTraversal.PartialMixed
import SplayTraversal.ActualComponents

/-! Exact cross-component pairs of the original bottom-up Splay frames.
Past query ranks separate the active dictionary into open intervals. -/
namespace SplayTraversal.Physical.Gap
open SplayTree BinaryTree SplayOrdinary Finset
noncomputable section

attribute [local instance] Classical.propDecidable
variable {m : Nat}

def upperExterior (w : Fin m→Nat) (i : Fin m) (x : Nat) : Prop :=
  ∃u : Fin m,u < i ∧ w i < w u ∧ w u≤x

def inComponent (w : Fin m→Nat) (i : Fin m) (x : Nat) : Prop :=
  boundary w i ≤ x ∧ ¬upperExterior w i x

/-- Direct identification of the interval between the genuine previous
queries, without counting any unqueried key as a guard. -/
theorem component_iff (w : Fin m→Nat) (i : Fin m) (x : Nat) :
    inComponent w i x ↔ (∀u < i,w u < w i → w u < x) ∧ (∀u < i,w i < w u → x < w u) := by
  constructor
  · rintro ⟨lo,hi⟩
    refine ⟨fun u ui wu=>(prior_le w ui wu).trans lo,?_⟩
    intro u ui wu
    exact lt_of_not_ge (fun hu=>hi ⟨u,ui,wu,hu⟩)
  · rintro ⟨lo,hi⟩
    constructor
    · apply Finset.sup_le
      intro u mem
      split
      · exact lo u (mem_Iio.1 mem) (by assumption)
      · omega
    · rintro ⟨u,ui,wu,h⟩
      exact (hi u ui wu).not_ge h

def separated (mark : Nat→Bool) : List (Frame Nat)→Nat
  | a::b::tail => (if mark a.key=mark b.key then 0 else 1)+separated mark tail
  | _ => 0

private theorem split_bill (b : Nat) (upper : Nat→Bool) (fs : List (Frame Nat)) :
    separated (fun x=>decide (b≤x) && !upper x) fs ≤
      mixed b fs + ((fs.map Frame.key).filter upper).length := by
  induction fs using List.twoStepInduction with
  | nil => simp [separated,mixed]
  | singleton a => by_cases au : upper a.key <;> simp [separated,mixed,au]
  | cons_cons a c fs ih =>
    by_cases al : a.key<b <;> by_cases cl : c.key<b <;>
      by_cases au : upper a.key <;> by_cases cu : upper c.key <;>
      simp [separated,mixed,al,cl,Nat.le_of_not_lt,Nat.not_le_of_gt,au,cu] at * <;> omega

theorem upper_single {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (av : Avoid231 w) (i : Fin m) :
    (((descend (splaySeq T w i.castSucc) (w i)).2.map Frame.key).filter
        (fun x=>decide (upperExterior w i x))).length ≤ 1 := by
  classical
  let state:=splaySeq T w i.castSucc
  let keys:=(descend state (w i)).2.map Frame.key
  let highs:=keys.filter (fun x=>decide (upperExterior w i x))
  change highs.length≤1
  have real:=visited_native (seq_bst bst w i.castSucc) (seq_member (has i) w i.castSucc)
  have uniq:=visited_nodup (w i) (seq_bst bst w i.castSucc)
  rw [real] at uniq
  have no : keys.Nodup := List.nodup_reverse.mp (List.pairwise_append.mp uniq).1
  have nd : highs.Nodup := no.filter _
  rw [←List.toFinset_card_of_nodup nd]
  apply Finset.card_le_one.mpr
  have old (x : Nat) (hx : x∈highs.toFinset) :
      ∃u : Fin m,u < i ∧ w i < w u ∧ w u=x ∧ x∈visited state (w i) := by
    obtain ⟨on,h⟩:=List.mem_filter.mp (List.mem_toFinset.mp hx)
    have seen : x∈visited state (w i) := by
      rw [real]
      exact List.mem_append_left _ (List.mem_reverse.mpr on)
    have ex : upperExterior w i x := of_decide_eq_true h
    obtain ⟨u,ui,up,le⟩:=ex
    exact ⟨u,ui,up,le_antisymm le (le_of_not_gt (fun gt=>upper_block w bst has av ui up gt seen)),seen⟩
  intro x hx y hy
  obtain ⟨u,ui,up,rfl,sx⟩:=old x hx
  obtain ⟨v,vi,vp,rfl,sy⟩:=old y hy
  exact unique_past_upper w bst has av i ui vi up vp sx sy

/-- True disjoint paired frames with exactly one endpoint in the present
unqueried component, for an arbitrary successful 231-avoiding partial word. -/
private theorem split_mixed_le_twelve {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w) :
    ∑i : Fin m,separated (fun x=>decide (inComponent w i x))
      (descend (splaySeq T w i.castSucc) (w i)).2 ≤ 12*m := by
  classical
  have lower:=partial_mixed w bst has av distinct
  have row (i : Fin m) : separated (fun x=>decide (inComponent w i x))
      (descend (splaySeq T w i.castSucc) (w i)).2 ≤
      mixed (boundary w i) (descend (splaySeq T w i.castSucc) (w i)).2+1 := by
    have eq : (fun x=>decide (inComponent w i x))=
        (fun x=>decide (boundary w i≤x) && !decide (upperExterior w i x)) := by
      funext x
      by_cases lo : boundary w i≤x <;> by_cases hi : upperExterior w i x <;> simp [inComponent,lo,hi]
    rw [eq]
    exact (split_bill _ _ _).trans (Nat.add_le_add_left (upper_single w bst has av i) _)
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>row i)
  rw [Finset.sum_add_distrib] at total
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one] at total
  omega

/-- The exact native predicate used by the independent full exterior-frame
ledger, including every dictionary rank even when the word is partial. -/
theorem all_mixed_le_twelve {T : BinaryTree Nat} (w : Fin m→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w) :
    ∑i : Fin m,separated (fun x=>decide (InComponent w i x))
      (descend (splaySeq T w i.castSucc) (w i)).2 ≤ 12*m := by
  classical
  have pred (i x) : inComponent w i x ↔ InComponent w i x := component_iff w i x
  simpa only [pred] using split_mixed_le_twelve w bst has av distinct

#print axioms all_mixed_le_twelve
end
end SplayTraversal.Physical.Gap
