import Splay.CohortBudget
import Splay.CohortBudgetTariff
import Mathlib.Data.List.Perm.Subperm

/-! Counting interfaces for a trace's chronological owner changes. The coverings
are list subpermutations, so repeated true occurrences retain their multiplicities. -/
namespace DequeSplay.CohortBudget

theorem bill_perm {α : Type} {xs ys : List α} (pr : xs.Perm ys) (f : α → Nat) :
    bill xs f = bill ys f := (pr.map f).sum_eq

theorem bill_subperm {α : Type} {xs ys : List α} (pr : xs.Subperm ys) (f : α → Nat) :
    bill xs f ≤ bill ys f := by
  obtain ⟨zs,eq,sub⟩ := List.subperm_iff.mp pr
  exact (bill_sublist sub f).trans_eq (bill_perm eq f)

@[simp] theorem bill_append {α : Type} (xs ys : List α) (f : α → Nat) :
    bill (xs++ys) f = bill xs f + bill ys f := by simp [bill]

theorem bill_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    bill (xs.flatMap g) f = bill xs (fun x => bill (g x) f) := by
  induction xs with | nil => rfl | cons x xs ih => simp [ih]
theorem bill_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    bill (xs.map g) f = bill xs (fun x => f (g x)) := by simp [bill,List.map_map,Function.comp_def]

theorem bill_replicate {α : Type} (a : Nat) (x : α) (f : α → Nat) :
    bill (List.replicate a x) f = a*f x := by simp [bill]

structure OwnerStep where
  old : Nat
  next : Nat
  target : Nat
  deriving DecidableEq, Repr

def OwnerStep.low (h : Nat → Nat) (e : OwnerStep) :=
  nongrowth (capped h e.target) (e.old,e.next)
def OwnerStep.loss (h : Nat → Nat) (e : OwnerStep) :=
  drop (capped h e.target) (e.old,e.next)
def OwnerStep.current (e : OwnerStep) := (e.next,e.target)
def OwnerStep.sister (e : OwnerStep) := (e.old,e.next)

def steps (columns : List (Nat × List Nat)) : List OwnerStep :=
  columns.flatMap (fun c => (adj c.2).map (fun e => ⟨e.1,e.2,c.1⟩))

theorem step_scores (h : Nat → Nat) (columns : List (Nat × List Nat)) :
    bill (steps columns) (OwnerStep.low h) = columnFailures h columns ∧
    bill (steps columns) (OwnerStep.loss h) = columnDrops h columns := by
  constructor <;> simp [steps,bill_flatMap,bill_map,columnFailures,columnDrops,OwnerStep.low,OwnerStep.loss]

/-- Multi-member active rounds of one genuine donor. Ordinary internal
losses form a spatially ordered sublist of the real adjacent pairs.
Numbering excludes infinite stretches with just one member left. -/
structure ActiveRound where
  members : List Nat
  ordinary : List (Nat × Nat)
  ordered : ordinary.Sublist (adj members)

structure Release where
  donor : Nat
  children : List Nat
  rounds : List ActiveRound

def Release.ordinary (r : Release) : List OwnerStep :=
  r.rounds.flatMap (fun a => a.ordinary.map (fun xy => ⟨r.donor,xy.1,xy.2⟩))
def Release.descents (h : Nat → Nat) (r : Release) :=
  bill r.rounds (fun a => bill (adj a.members) (drop (capped h r.donor)))
def Release.roundFee (h : Nat → Nat) (r : Release) := (1+r.rounds.length)*h r.donor

theorem Release.ordinary_loss (h : Nat → Nat) (r : Release) :
    bill r.ordinary (OwnerStep.loss h) ≤ r.rounds.length*h r.donor + r.descents h := by
  simp only [Release.ordinary,Release.descents,bill_flatMap,bill_map]
  have go (xs : List ActiveRound) :
      bill xs (fun a => bill a.ordinary (fun xy => OwnerStep.loss h ⟨r.donor,xy.1,xy.2⟩)) ≤
        xs.length*h r.donor + bill xs (fun a => bill (adj a.members) (drop (capped h r.donor))) := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      have edge := all_age_row h r.donor a.ordered
      simp only [bill_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      change bill a.ordinary (fun xy => capped h xy.2 r.donor - capped h xy.2 xy.1) + _ ≤ _
      omega
  exact go _

/-- Real donor from which a nonordinary owner transition departs. At most B
such names are needed per multi-member round, and B further names after the
last round. -/
def exitCopies (B : Nat) (releases : List Release) : List Nat :=
  releases.flatMap (fun r => List.replicate (B*(1+r.rounds.length)) r.donor)

theorem all_negative (h : Nat → Nat) (B : Nat)
    (columns : List (Nat × List Nat)) (rs : List Release) (exits : List OwnerStep)
    (cover : (steps columns).Subperm ((rs.flatMap Release.ordinary) ++ exits))
    (external : (exits.map OwnerStep.old).Subperm (exitCopies B rs)) :
    columnDrops h columns ≤ (B+1)*bill rs (Release.roundFee h) + bill rs (Release.descents h) := by
  rw [←(step_scores h columns).2]
  have cov := bill_subperm cover (OwnerStep.loss h)
  rw [bill_append,bill_flatMap] at cov
  have x1 : bill exits (OwnerStep.loss h) ≤ bill (exits.map OwnerStep.old) h := by
    rw [bill_map]
    apply bill_mono
    intro e _
    simp only [OwnerStep.loss,drop,capped]
    omega
  have x2 := bill_subperm external h
  simp only [exitCopies,bill_flatMap,bill_replicate,Nat.mul_assoc] at x2
  rw [bill_mul] at x2
  have oo := bill_mono (xs:=rs) (fun r _ => r.ordinary_loss h)
  rw [bill_add] at oo
  have less : bill rs (fun r => r.rounds.length*h r.donor) ≤ bill rs (Release.roundFee h) := by
    apply bill_mono; intro r _; simp [Release.roundFee,Nat.add_mul]
  change bill (exits.map OwnerStep.old) h ≤ B * bill rs (Release.roundFee h) at x2
  nlinarith only [cov,x1,x2,oo,less]

/-- To bound the count of zero-growth transitions, use a separate fixed
young-age cutoff a. A sister pays at most once per true pairing round. -/
theorem young_failures (h : Nat → Nat) (a : Nat)
    (columns : List (Nat × List Nat)) (raw : List (Nat × Nat)) (young rest : List OwnerStep)
    (cover : (steps columns).Subperm (young++rest))
    (newUse : (young.map OwnerStep.current).Subperm raw)
    (sisterUse : (young.map OwnerStep.sister).Subperm ((List.replicate a raw).flatten)) :
    columnFailures h columns ≤ (a+1)*bill raw (nongrowth h) + rest.length := by
  have cov := bill_subperm cover (OwnerStep.low h)
  rw [(step_scores h columns).1,bill_append] at cov
  have tail : bill rest (OwnerStep.low h) ≤ rest.length := by
    clear cover cov
    induction rest with
    | nil => simp
    | cons e es ih =>
      have one : OwnerStep.low h e ≤ 1 := by unfold OwnerStep.low nongrowth; split <;> omega
      simp only [bill_cons,List.length_cons]
      omega
  have youngCost := bill_mono (xs:=young) (fun e _ => ordinary_nongrowth h e.old e.next e.target)
  rw [bill_add] at youngCost
  have new := bill_subperm newUse (nongrowth h)
  have sister := bill_subperm sisterUse (nongrowth h)
  rw [bill_map] at new sister
  have copies : bill ((List.replicate a raw).flatten) (nongrowth h) = a*bill raw (nongrowth h) := by
    clear sisterUse sister
    induction a with
    | zero => simp
    | succ a ih =>
      simp only [List.replicate_succ,List.flatten_cons,bill_append,ih,Nat.succ_mul]
      omega
  rw [copies] at sister
  change bill young (OwnerStep.low h) ≤
    bill young (fun e => nongrowth h (e.old,e.next)) + bill young (fun e => nongrowth h (e.next,e.target)) at youngCost
  simp only [OwnerStep.current,OwnerStep.sister] at sister new
  nlinarith only [cov,tail,youngCost,sister,new]

end DequeSplay.CohortBudget
