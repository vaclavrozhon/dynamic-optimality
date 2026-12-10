import Geometry.TraversalOrdinalTransfer

/-! An unconditional sparse-fork seed from the physical coefficient-one
cut. At a dyadic fork threshold the retained tree has at most one fork.
The populations of all high trees and stopped bottom trees are disjoint. -/
namespace DequeSplit.ForkRecurrence
open DequeTraversal.DiagonalPrune

private theorem row_card (gs : List Span) (row : List Nat) : contacts gs row≤gs.length := by
  induction gs with
  | nil => simp [contacts]
  | cons g gs ih =>
    have one := rowHit_le_one g row
    simp only [contacts,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private theorem group_card (T : Tree) (C : DequeSplit.Ceilings) (xs : List Int) (b : Nat) (gs : List Span) :
    T.genGroupCost C xs b gs≤gs.length*T.size := by
  have h := sum_rows (T.genRows C xs b) (contacts gs) (fun _=>gs.length) (fun r _=>row_card gs r)
  have sumConst (l : List (List Nat)) : (l.map (fun _=>gs.length)).sum=gs.length*l.length := by
    induction l with
    | nil => simp
    | cons a t ih => simp [ih,Nat.mul_succ,Nat.add_comm]
  rwa [sumConst,Tree.genRows_length] at h

theorem own_small (T : Tree) (C : DequeSplit.Ceilings) (xs : List Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs) :
    T.genCost C xs 0≤(Tree.runCoefficient+1)*(2*T.branchCount+2)*T.size := by
  let gs := BranchSpans.spans (T.branchRanks 0) 0 T.size
  have blocks := BranchSpans.spans_length (T.branchRanks 0) 0 T.size
  have flags : BranchSpans.count (T.branchRanks 0) 0 T.size≤T.branchCount := by
    have h := List.length_filter_le (p:=fun k=>decide (0≤k ∧ k<0+T.size)) (l:=T.branchRanks 0)
    change (List.filter _ _).length≤T.branchCount
    simpa only [Tree.branchRanks_length] using h
  have groups : gs.length≤2*T.branchCount+1 := by change _≤_ at blocks;dsimp only [gs];omega
  have cell := Nat.le_trans (group_card T C xs 0 gs) (Nat.mul_le_mul_right T.size groups)
  have exp := gen_partition_expansion T C xs dim ord fresh
  change T.genCost C xs 0≤(Tree.runCoefficient+1)*(T.size+T.genGroupCost C xs 0 gs) at exp
  have fee : T.size+T.genGroupCost C xs 0 gs≤(2*T.branchCount+2)*T.size := by
    simp only [Nat.add_mul,Nat.succ_mul] at cell ⊢;omega
  rw [Nat.mul_assoc]; exact Nat.le_trans exp (Nat.mul_le_mul_left _ fee)

def minor := 4*(Tree.runCoefficient+1)

theorem one_fork (E : Instance) (one : E.tree.branchCount≤1) : E.inc≤minor*E.tree.size := by
  have h := own_small E.tree (Ceilings.translated E.C E.base) E.xs E.dim E.ordered E.fresh
  rw [cost_translated _ _ _ _ _ E.dim,Nat.add_zero] at h
  have x : (Tree.runCoefficient+1)*(2*E.tree.branchCount+2)≤minor := by
    rw [minor,Nat.mul_comm 4]
    apply Nat.mul_le_mul_left;omega
  exact Nat.le_trans (incidence_le_raw E) (Nat.le_trans h (Nat.mul_le_mul_right _ x))

def logPrice := (cutPrice (Tree.runCoefficient+1)+1)*(1+minor)

private theorem sum_fee (B : List Instance) (j : Nat) (h : ∀e∈B,
    e.inc≤logPrice*(e.tree.size+e.tree.branchCount*j)) :
    total B Instance.inc≤logPrice*(total B (fun e=>e.tree.size)+total B (fun e=>e.tree.branchCount)*j) := by
  induction B with
  | nil => simp [total]
  | cons e B ih =>
    have a := h e List.mem_cons_self
    have b := ih (fun w m=>h w (List.mem_cons_of_mem e m))
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_mul] at *
    omega

theorem dyadic (j : Nat) (E : Instance) (bound : E.tree.branchCount≤2^j) :
    E.inc≤logPrice*(E.tree.size+E.tree.branchCount*j) := by
  have low : minor≤logPrice := by
    unfold logPrice;rw [Nat.add_mul,Nat.one_mul];omega
  induction j generalizing E with
  | zero =>
    simp only [Nat.pow_zero] at bound
    simpa using Nat.le_trans (one_fork E bound) (Nat.mul_le_mul_right E.tree.size low)
  | succ j ih =>
    let t := 2^j
    have lim : E.tree.branchCount≤t*2 := by simpa [t,Nat.pow_succ] using bound
    by_cases small : E.tree.branchCount≤t
    · exact Nat.le_trans (ih E small) (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ j)) _))
    · let p := cutPrice (Tree.runCoefficient+1)
      have pos : 1≤t := Nat.pow_pos (by decide)
      obtain ⟨U,B,sz,ht,eb,all,cut⟩ :=
        physical_cut _ gen_partition_expansion E t pos (by omega)
      have one : U.tree.branchCount≤1 := by
        apply Classical.byContradiction; intro large
        have bad := Nat.mul_le_mul_right (t+1) (show 2≤U.tree.branchCount by omega)
        omega
      have high := one_fork U one
      have bs := sum_fee B j (fun w m=>ih w (all w m))
      have bsum := Nat.le_trans bs (Nat.mul_le_mul_left logPrice
        (Nat.add_le_add_left (Nat.mul_le_mul_right j eb) _))
      have u : p*(U.tree.size+E.tree.branchCount+U.inc)≤
          logPrice*(U.tree.size+E.tree.branchCount) := by
        have g : U.tree.size+E.tree.branchCount+U.inc≤(1+minor)*(U.tree.size+E.tree.branchCount) := by
          simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add];omega
        calc
          _ ≤ p*((1+minor)*(U.tree.size+E.tree.branchCount)) := Nat.mul_le_mul_left _ g
          _ ≤ (p+1)*((1+minor)*(U.tree.size+E.tree.branchCount)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ p)
          _ = _ := by rw [←Nat.mul_assoc];rfl
      change E.inc≤total B Instance.inc+p*(U.tree.size+E.tree.branchCount+U.inc) at cut
      have allCosts := Nat.le_trans cut (Nat.add_le_add bsum u)
      rw [←sz]
      simp only [Nat.mul_succ,Nat.mul_add] at allCosts ⊢;omega

theorem gen_fork_log (T : Tree) (C : DequeSplit.Ceilings) (xs : List Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs) :
    T.genCost C xs 0≤(Tree.runCoefficient+1)*(1+logPrice)*
      (T.size+T.branchCount*(T.branchCount.log2+1)) := by
  let E := direct T xs C dim ord fresh
  let j := T.branchCount.log2+1
  have lim : T.branchCount≤2^j := by
    by_cases z : T.branchCount=0
    · simp [z]
    · exact Nat.le_of_lt (Nat.lt_log2_self)
  have fee := dyadic j E lim
  change E.inc≤logPrice*(T.size+T.branchCount*j) at fee
  have ex := gen_partition_expansion T C xs dim ord fresh
  change T.genCost C xs 0≤(Tree.runCoefficient+1)*(T.size+E.inc) at ex
  have g : T.size+E.inc≤(1+logPrice)*(T.size+T.branchCount*j) := by
    rw [Nat.add_mul,Nat.one_mul];omega
  rw [Nat.mul_assoc]; exact Nat.le_trans ex (Nat.mul_le_mul_left _ g)

#print axioms gen_fork_log
end DequeSplit.ForkRecurrence
