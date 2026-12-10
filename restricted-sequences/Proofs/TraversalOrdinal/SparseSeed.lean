import Audits.TraversalClockStep
import TraversalOrdinal.DoubleCompression
import TraversalOrdinal.Physical

/-! Exact conversion from the generalized order-five sparse-fork tariff
to the MWYZ diagonal on physical ordinary Greedy preorder. -/
namespace DequeTraversal.DiagonalPrune.MWYZ
open DequeSplit DequeSplit.ForkRecurrence DequeHeights DequeGeometry DequePathSearch SplayTree

def forkPrice := cutPrice (DequeSplit.Tree.runCoefficient+1)
structure ForkClock where
  width : Nat → Nat
  rank : Nat → Nat
  cutoff : Nat
  smallFee : Nat
  width_mono : ∀{x y}, x≤y → width x≤width y
  rank_mono : ∀{x y}, x≤y → rank x≤rank y
  small : ∀n, alpha0 n<cutoff → width n ≤ smallFee
  step : ∀n, cutoff≤alpha0 n → 1≤width n ∧ width n<n ∧ rank (width n)<rank n
  at_most : ∀n, cutoff≤alpha0 n → rank n≤2*alphaHierarchy 1 n

noncomputable def baseClock : ForkClock :=
  ⟨sparseWidth,doubleRank,8192,smallWidthFee,(fun h=>sparseWidth_mono h),
    (fun h=>doubleRank_mono h),sparseWidth_small,
    (fun n h=>⟨sparseWidth_pos n,sparseWidth_descent n h,doubleRank_drop n h⟩),doubleRank_le⟩

def clockPrice (fee D : Nat) := (forkPrice+1)*(1+D)*(1+fee)
def clockRawPrice (fee D : Nat) := (DequeSplit.Tree.runCoefficient+1)*(1+2*clockPrice fee D)
abbrev firstPrice := clockPrice smallWidthFee
abbrev rawPrice := clockRawPrice smallWidthFee

def WidthInput (w : Nat→Nat) (D : Nat) := ∀(T : DequeSplit.Tree) (C : Ceilings) (xs : List Int),
  xs.length=T.size → T.ordered → T.Fresh xs →
  T.genCost C xs 0 ≤ D*(T.size+T.branchCount*w T.branchCount)

noncomputable abbrev OrderFiveInput := WidthInput sparseWidth

private theorem fork_size (T : DequeSplit.Tree) : T.branchCount≤T.size := by
  induction T with
  | nil => simp [DequeSplit.Tree.branchCount,DequeSplit.Tree.size]
  | node l s dir r ih jh =>
    simp only [DequeSplit.Tree.branchCount,DequeSplit.Tree.size]; split <;> omega

private theorem old_inc (cl : ForkClock) (D : Nat) (old : WidthInput cl.width D) (E : Instance) :
    E.inc≤D*(E.tree.size+E.tree.branchCount*cl.width E.tree.branchCount) := by
  have h := old E.tree (Ceilings.translated E.C E.base) E.xs E.dim E.ordered E.fresh
  rw [cost_translated _ _ _ _ _ E.dim,Nat.add_zero] at h
  exact Nat.le_trans (incidence_le_raw E) h

private theorem small_inc (cl : ForkClock) (D : Nat) (old : WidthInput cl.width D) (E : Instance)
    (small : alpha0 E.tree.branchCount < cl.cutoff) : E.inc≤clockPrice cl.smallFee D*E.tree.size := by
  have h := old_inc cl D old E
  have fork := Nat.mul_le_mul (fork_size E.tree) (cl.small _ small)
  have combined : E.tree.size+E.tree.branchCount*cl.width E.tree.branchCount ≤ (1+cl.smallFee)*E.tree.size := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm cl.smallFee];omega
  have cap : D*(1+cl.smallFee)≤clockPrice cl.smallFee D := by
    have le : D≤(forkPrice+1)*(1+D) := by rw [Nat.add_mul,Nat.one_mul];omega
    exact Nat.mul_le_mul_right _ le
  calc
    _ ≤ D*((1+cl.smallFee)*E.tree.size) := Nat.le_trans h (Nat.mul_le_mul_left _ combined)
    _ = (D*(1+cl.smallFee))*E.tree.size := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ cap

theorem first_row_from_width (cl : ForkClock) (D : Nat) (old : WidthInput cl.width D) : RawSeed rows (clockRawPrice cl.smallFee D) := by
  let K := DequeSplit.Tree.runCoefficient+1
  let P := physicalCosts K gen_partition_expansion
  have price : P.price*(1+D)≤clockPrice cl.smallFee D := by
    change forkPrice*(1+D)≤(forkPrice+1)*(1+D)*(1+cl.smallFee)
    have cap := Nat.mul_le_mul_right (1+D) (Nat.le_succ forkPrice)
    exact Nat.le_trans cap (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((forkPrice+1)*(1+D)) (show 1≤1+cl.smallFee by omega))
  have cost := clock_step P D (clockPrice cl.smallFee D) cl.width cl.rank (fun n=>cl.cutoff≤alpha0 n)
    (old_inc cl D old) (fun e h=>small_inc cl D old e (by change ¬cl.cutoff≤alpha0 e.tree.branchCount at h;omega))
    price (fun {_ _} h=>cl.width_mono h) (fun {_ _} h=>cl.rank_mono h)
    cl.step
  intro T C xs dim ord fresh
  let E := direct T xs C dim ord fresh
  let units := T.size+T.branchCount*alphaHierarchy 1 T.branchCount
  have inc : E.inc≤(2*clockPrice cl.smallFee D)*units := by
    by_cases big : cl.cutoff≤alpha0 T.branchCount
    · have bound := cl.at_most _ big
      have h := cost E
      change E.inc≤clockPrice cl.smallFee D*(T.size+T.branchCount*cl.rank T.branchCount) at h
      have top := Nat.mul_le_mul_left T.branchCount bound
      rw [show T.branchCount*(2*alphaHierarchy 1 T.branchCount)=2*(T.branchCount*alphaHierarchy 1 T.branchCount) from
        Nat.mul_left_comm _ _ _] at top
      have pool : T.size + T.branchCount*cl.rank T.branchCount ≤ 2*units := by dsimp [units];omega
      calc
        _ ≤ clockPrice cl.smallFee D*(2*units) := Nat.le_trans h (Nat.mul_le_mul_left _ pool)
        _ = (2*clockPrice cl.smallFee D)*units := by rw [Nat.mul_left_comm,Nat.mul_assoc]
    · have h := small_inc cl D old E (by change alpha0 T.branchCount < cl.cutoff;omega)
      change E.inc≤clockPrice cl.smallFee D*T.size at h
      have u : T.size≤units := by dsimp [units];omega
      exact Nat.le_trans h (Nat.mul_le_mul (by omega) u)
  have ex := gen_partition_expansion T C xs dim ord fresh
  change T.genCost C xs 0≤K*(T.size+E.inc) at ex
  have u : T.size≤units := by dsimp [units];omega
  have entire : T.size+E.inc≤(1+2*clockPrice cl.smallFee D)*units := by rw [Nat.add_mul,Nat.one_mul];omega
  change T.genCost C xs 0≤K*(1+2*clockPrice cl.smallFee D)*units
  rw [Nat.mul_assoc];exact Nat.le_trans ex (Nat.mul_le_mul_left _ entire)

theorem first_row_from_order_five (D : Nat) (old : OrderFiveInput D) : RawSeed rows (rawPrice D) :=
  first_row_from_width baseClock D old

theorem ordinary_from_order_five (D : Nat) (old : OrderFiveInput D)
    (start : SearchTree) (ord : start.Ordered) (T : DequeSplit.Tree)
    (dim : start.inorder.length=T.size) :
    ∃G c,∃ps : List (Nat×Int), SamePast start.height start.initialHistory G ∧
      HistoryRun G start.inorder start.height (T.preorder 0) c ∧
      (∀j,start.height ≤ j → j ≤ start.height+T.size → Dictionary G j start.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧
      c ≤ (DequeSplit.Tree.runCoefficient+1)*(1+3*rawPrice D)*
        amp (rawPrice D)^(alphaOmega T.branchCount-1)*T.size+3*T.size ∧
      ∀j z,(j,z)∈ps ↔ start.height ≤ j ∧ j < start.height+T.size ∧ G.mark z j := by
  have pos : 1≤rawPrice D := by
    unfold rawPrice clockRawPrice; apply Nat.mul_pos <;> omega
  exact actual_named_preorder (rawPrice D) pos (first_row_from_order_five D old) start ord T dim

#print axioms first_row_from_order_five
#print axioms ordinary_from_order_five
end DequeTraversal.DiagonalPrune.MWYZ
