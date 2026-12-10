module
public import SplayLaminar.RetainedForks
import Mathlib.Tactic

/-! Price the actual pairs of consecutive bottom-up descent frames. An
old frame can pay at most its unique mate; clipping to active fine names
preserves this bound even if the two names have the same coarse label. -/
@[expose] public section
namespace SplayLaminar.Preorder
open SplayTree BinaryTree SplayOrdinary SplayTraversal.Physical Finset Classical
noncomputable section

def pairFee (old : Nat→Bool) (x : Nat) : List Nat→Nat
  | [] | [_] => 0
  | a::b::tail => (if x=a ∧ old b then 1 else 0) + (if x=b ∧ old a then 1 else 0) +
      pairFee old x tail

theorem pairFee_bound (A : Finset Nat) (old : Nat→Bool) (xs : List Nat) :
    (∑x∈A,pairFee old x xs)≤(xs.filter old).length := by
  have one (a b : Nat) : (∑x∈A,if x=a ∧ old b then 1 else 0) ≤ (if old b then 1 else 0 : Nat) := by
    by_cases test : old b=true
    · simp [test,Finset.sum_ite_eq',apply_ite (fun x:Nat=>x≤1)]
    · simp [test]
  induction xs using List.twoStepInduction with
  | nil => simp [pairFee]
  | singleton a => simp [pairFee]
  | cons_cons a b xs ih =>
    simp only [pairFee,sum_add_distrib]
    have pay := Nat.add_le_add (Nat.add_le_add (one a b) (one b a)) ih
    apply pay.trans
    cases va : old a <;> cases vb : old b <;> simp [va,vb,List.filter_cons] <;> omega

namespace Execution
variable (H : Execution)
def old (t x : Nat) : Prop := ∃u<t,(H.row u).key=x
def frames (t : Nat) := ((descend (H.atDate t).state (H.row t).key).2.map Frame.key)
def physicalFee (z : Nat×Nat) := pairFee (fun x=>decide (H.old z.1 x)) z.2 (H.frames z.1)
def historical (K : Finset Nat) := ∑t∈K,((H.frames t).filter (fun x=>decide (H.old t x))).length

theorem old_budget (D : Finset Nat) (K : Finset Nat) (cover : H.kept D⊆K) :
    (H.scene D H.physicalFee).account.partners≤H.historical K := by
  let S := H.scene D H.physicalFee
  have all (z : Nat×Nat) (zm : z∈S.occupied) : z.1∈K := by
    have pos := (H.scene_active zm).1
    exact cover (mem_filter.2 ⟨mem_range.2 pos.1,pos⟩)
  have parts := sum_fiberwise_of_maps_to (s:=S.occupied) (t:=K) (g:=Prod.fst) all H.physicalFee
  change (∑z∈S.occupied,H.physicalFee z) ≤ _
  rw [←parts]
  apply sum_le_sum
  intro t tm
  let B := S.occupied.filter (fun z=>z.1=t)
  have eq : (∑z∈B,H.physicalFee z)=
      ∑x∈B.image Prod.snd,pairFee (fun y=>decide (H.old t y)) x (H.frames t) := by
    rw [sum_image]
    · apply sum_congr rfl
      intro z zm
      simp only [physicalFee,(mem_filter.1 zm).2]
    · intro a am b bm e
      exact Prod.ext ((mem_filter.1 am).2.trans (mem_filter.1 bm).2.symm) e
  exact eq.le.trans (pairFee_bound _ _ _)

#print axioms old_budget
end Execution
end
end SplayLaminar.Preorder
