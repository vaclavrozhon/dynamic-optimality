import SplaySplit.PerturbedUnselectedSingles
import SplaySplit.PerturbedPhaseColors
import SplayLaminar.PacketEstimate

/-! The complete proper-arm colored tariff for literal destructive Splay
branches. Pure packet combinatorics is reused without changing its states.
The native inputs are the split-specific far tariff and the key-owned extra-single
exterior census proved in the preceding modules. -/
namespace SplaySplit.Perturbed
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical
open SplayTraversal.Fringe Finset
open DequeSplay DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.Arm SplayLaminar.Arm.Capped SplaySplit.Perturbed.Packet
open SplayLaminar.Packet (captured palette phaseDate phase_ends proper_estimate)
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem scaled_far {t d q p V F : Nat} (positive : 1 ≤ t)
    (all : ∀ k : Nat, (k + 1) * F ≤ (k + 1) * (3 * (d * k) + 7 * q + p) + 2 * V) :
    t * F ≤ 3 * t^2 * d + t * (7 * q + p) + 2 * V := by
  have invoice := all (t - 1)
  rw [Nat.sub_add_cancel positive] at invoice
  have less : t - 1 ≤ t := Nat.sub_le _ _
  have bound := Nat.mul_le_mul_left t (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left d less)) (7 * q)) p)
  calc
    _ ≤ _ := invoice
    _ ≤ t * (3 * (d * t) + 7 * q + p) + 2 * V := Nat.add_le_add_right bound _
    _ = _ := by ring

namespace PhaseSweep
variable {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} {P : ProperBand H lo hi a b} (A : PhaseSweep P)

theorem cubic (f : Nat → Nat) (mono : Monotone f) (one : A.sweep.Singles f)
    (t : Nat) (positive : 1 ≤ t) :
    t * (∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card) ≤
      physicalConstant * (t^4 * ((palette (A.sweep.state 0) f).card + 1) +
        t^2 * ((∑ i ∈ during a b, H.positive i (lo i.castSucc) hi) +
          (∑ i ∈ during a b, H.singleFee i (lo i.castSucc) hi) + 1) +
          ∑ i ∈ during a b, (H.rowHits i (lo i.castSucc) hi).length) := by
  let cap := hi + 1
  let X := A.sweep.selected f
  let Z := A.sweep.marked X cap
  let g := (palette (A.sweep.state 0) f).card
  let q := A.sweep.positives
  let p := ∑ i ∈ during a b, H.singleFee i (lo i.castSucc) hi
  let V := ∑ i ∈ during a b, (H.rowHits i (lo i.castSucc) hi).length
  let R := A.sweep.farCells f
  let L := (A.sweep.lossRows f Z).card
  let fine := A.sweep.farCells (SplayLaminar.GapProjection.fineColor Z)
  let chosen := A.sweep.chosenSingles X
  let quiet := A.sweep.quietSingles f Z
  let ownRows := ∑ i : Fin n, (A.sweep.step i).paidOwn
  let projected := ∑ i : Fin n, (A.sweep.step i).projectionSingles Z cap
  let losses := ∑ i : Fin n, (A.sweep.step i).selectionLosses X
  let J := ∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card
  have capTop (y : Nat) (ym : y ∈ (A.sweep.state 0).inorder) : y < cap := by
    rw [A.states] at ym
    exact Nat.lt_succ_of_le (clip_range _ _ _ _ ym).2
  have native := A.volume
  have rootVolume : (∑ i : Fin n, (A.sweep.step i).roots.card) ≤ V :=
    (sum_le_sum (fun i _ => (A.sweep.step i).root_volume)).trans
      ((Nat.le_add_right _ _).trans native)
  have farVolume : A.sweep.farVolume ≤ V := (Nat.le_add_left _ _).trans native
  have ownCount : ownRows ≤ q := sum_le_sum (fun i _ => Nat.le_add_right _ _)
  have payOwn : A.sweep.extraFees ≤ p := A.extra_bound
  have payFar : A.farExtra ≤ p := by
    have pool := A.extra_partition
    change A.sweep.extraFees + A.farExtra ≤ p at pool
    omega
  have resets := A.sweep.resets_le_colors f mono
  have smaller : (∑ i : Fin n, ((A.sweep.step i).resetsAt f).card) ≤ R :=
    (sum_le_sum (fun i _ => (A.sweep.step i).reset_list_price f)).trans resets
  have cover (y : Nat) (ym : y ∈ (A.sweep.state 0).inorder) :
      f y ∈ palette (A.sweep.state 0) f := List.mem_toFinset.2 (List.mem_map_of_mem ym)
  have regular (k : Nat) (kp : 1 ≤ k) : k * R ≤ 3 * k^2 * g + k * (7 * q + p) + 2 * V := by
    have raw := scaled_far (d := g) (q := q) (p := A.farExtra) (V := A.sweep.farVolume) (F := R) kp
      (fun s => by simpa only [g, q, R] using A.far_bill f mono _ cover s)
    exact raw.trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.add_le_add_left payFar _)) _)
      (Nat.mul_le_mul_left 2 farVolume))
  have prep : t^2 * R ≤ 3 * t^4 * g + t^2 * (7 * q + p) + 2 * V := by
    have raw := regular (t^2) (Nat.one_le_pow _ _ positive)
    convert raw using 1 <;> ring
  have selection : 2 * t^2 * X.card ≤ (2 * g + 1) * t^4 + 4 * V + 2 * t^2 * (R + q) := by
    have raw := A.sweep.selection_bound mono one (t^2)
    rw [sum_add_distrib] at raw
    have large := Nat.mul_le_mul_left (2 * t^2) (Nat.add_le_add smaller ownCount)
    have volume := Nat.mul_le_mul_left 4 rootVolume
    have full := raw.trans (Nat.add_le_add (Nat.add_le_add_left volume _) large)
    convert full using 1 <;> ring
  have marks := A.sweep.marked_size X cap capTop
  have packets : 2 * t * L ≤ (2 * g + Z.card + 2) * t^2 + 4 * V :=
    (A.sweep.loss_census mono one Z t).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 rootVolume) _)
  have finer : t * fine ≤ 3 * t^2 * (Z.card + 1) + t * (7 * q + p) + 2 * V := by
    have raw := scaled_far (d := Z.card + 1) (q := q) (p := A.farExtra)
      (V := A.sweep.farVolume) (F := fine) positive
      (fun s => by simpa only [q, fine] using A.fine_far_bill Z s)
    exact raw.trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left t (Nat.add_le_add_left payFar _)) _)
      (Nat.mul_le_mul_left 2 farVolume))
  have separate : ∀ i x, (A.sweep.step i).source = some x →
      ∀ p ∈ (A.sweep.state 0).inorder, ∀ y ∈ (A.sweep.state 0).inorder,
        p < x → x < y → f p ≠ f y := by
    intro i x src p pm y _ px xy same
    have low := mono px.le
    have high := mono xy.le
    have bad := one i x src y (by assumption) (by omega)
    omega
  have picked : ∀ i m, (A.sweep.step i).ownMatch = some m →
      ∀ z p, (z, some p) ∈ captured m → f p ≠ f z → p ∈ X :=
    fun i m op z p cap diff => A.sweep.cross_selected ((A.sweep.step i).cross_left f op cap diff)
  have chosenPrice : chosen ≤ 3 * q + p + 4 * X.card + R := by
    have raw := A.selected_fees f X separate picked
    change chosen ≤ 3 * ownRows + 4 * X.card + (∑ i, (A.sweep.step i).chargedFar f) + A.sweep.extraFees at raw
    change (∑ i, (A.sweep.step i).chargedFar f) ≤ R at resets
    omega
  have quietPrice : quiet ≤ 3 * q + 2 * (2 * g + Z.card + 2) + p := by
    have raw := A.unselected_single_colors f mono one Z
    change quiet ≤ 3 * ownRows + 2 * (2 * g + Z.card + 2) + A.sweep.extraFees at raw
    omega
  have invoices := A.sweep.row_invoices mono cap capTop
  obtain ⟨projectionPrice, nearPrice⟩ := invoices
  change projected ≤ 2 * L + quiet + chosen at projectionPrice
  change A.sweep.nearCells f ≤ ownRows + quiet + chosen + 2 * (losses + L) at nearPrice
  have arm : losses ≤ Sweep.sparseConstant * (2 * Z.card + q + projected + fine) := by
    have raw := A.sweep.selected_sparse f cap capTop
    change losses ≤ Sweep.sparseConstant * (2 * Z.card + ownRows + projected + fine) at raw
    exact raw.trans (Nat.mul_le_mul_left _ (by omega))
  have whole : J ≤ g + A.sweep.nearCells f + R := A.word_colors f mono one
  have bill := proper_estimate t Sweep.sparseConstant g q p V R X.card Z.card L R fine chosen quiet
    projected losses (A.sweep.nearCells f) J positive prep selection marks packets (regular t positive)
    finer chosenPrice quietPrice projectionPrice arm (by omega) whole
  change t * J ≤ physicalConstant * (t^4 * (g + 1) + t^2 * (q + p + 1) + V) at bill
  have rows := A.positives
  change q ≤ ∑ i ∈ during a b, H.positive i (lo i.castSucc) hi at rows
  apply bill.trans
  apply Nat.mul_le_mul_left physicalConstant
  exact Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left (t^2) (Nat.add_le_add_right (Nat.add_le_add_right rows p) 1)) _) _

end PhaseSweep

namespace ProperBand
variable {n hi : Nat} {H : BranchTrace n} {lo : Fin (n + 1) → Nat}
    {a b : Fin (n + 1)} (P : ProperBand H lo hi a b)

include P in
/-- A public interval statement on the literal split branch. Own sources
have singleton colors in the initial interval; passive colors can contain
arbitrarily many physical keys. -/
theorem cubic (f : Nat → Nat) (mono : Monotone f)
    (single : ∀ i ∈ during a b, lo i.castSucc ≤ H.query i → H.query i ≤ hi →
      ∀ y ∈ (clip (lo a) hi (H.tree a)).inorder, f y = f (H.query i) → y = H.query i)
    (t : Nat) (positive : 1 ≤ t) :
    t * (∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card) ≤
      physicalConstant * (t^4 * ((palette (clip (lo a) hi (H.tree a)) f).card + 1) +
        t^2 * ((∑ i ∈ during a b, H.positive i (lo i.castSucc) hi) +
          (∑ i ∈ during a b, H.singleFee i (lo i.castSucc) hi) + 1) +
          ∑ i ∈ during a b, (H.rowHits i (lo i.castSucc) hi).length) := by
  obtain ⟨A⟩ := P.phase_exists
  have first : phaseDate a b 0 = a := by
    rw [phaseDate, min_eq_right (Fin.zero_le b), max_eq_left (Fin.zero_le a)]
  have initial : A.sweep.state 0 = clip (lo a) hi (H.tree a) := by
    rw [A.states, A.cuts, first]
  have eligible : A.sweep.Singles f := by
    intro i x src y ym eq
    obtain ⟨wx, im, lower, upper⟩ := SweepRow.original_source (A.real i) src
    have floor : A.sweep.cut i.castSucc = lo i.castSucc :=
      (A.cuts _).trans (congrArg lo ((phase_ends P.ordered i).1 im).1)
    rw [floor] at lower
    rw [initial] at ym
    exact (single i im lower upper y ym (eq.trans (congrArg f wx.symm))).trans wx
  have raw := A.cubic f mono eligible t positive
  simpa only [initial] using raw

def colorScale (e : Nat) := (physicalConstant * e)^4 + (physicalConstant * e)^2

include P in
/-- For every fixed precision the physical volume has coefficient one.
All other coefficients depend only on that precision. -/
theorem absorb (f : Nat → Nat) (mono : Monotone f)
    (single : ∀ i ∈ during a b, lo i.castSucc ≤ H.query i → H.query i ≤ hi →
      ∀ y ∈ (clip (lo a) hi (H.tree a)).inorder, f y = f (H.query i) → y = H.query i)
    (e : Nat) (positive : 1 ≤ e) :
    e * (∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card) ≤
      colorScale e * ((palette (clip (lo a) hi (H.tree a)) f).card +
        (∑ i ∈ during a b, H.positive i (lo i.castSucc) hi) +
        (∑ i ∈ during a b, H.singleFee i (lo i.castSucc) hi) + 1) +
          ∑ i ∈ during a b, (H.rowHits i (lo i.castSucc) hi).length := by
  let C := physicalConstant
  let t := C * e
  let g := (palette (clip (lo a) hi (H.tree a)) f).card
  let q := (∑ i ∈ during a b, H.positive i (lo i.castSucc) hi) +
    ∑ i ∈ during a b, H.singleFee i (lo i.castSucc) hi
  let V := ∑ i ∈ during a b, (H.rowHits i (lo i.castSucc) hi).length
  let J := ∑ i ∈ during a b, (colors f (H.rowHits i (lo i.castSucc) hi)).card
  have cp : 1 ≤ C := by
    have nonzero : 0 < C := by dsimp [C, physicalConstant]; positivity
    omega
  have tp : 1 ≤ t := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.ne_of_gt cp) (Nat.ne_of_gt positive))
  have raw := P.cubic f mono single t tp
  change (C * e) * J ≤ C * (t^4 * (g + 1) + t^2 * (q + 1) + V) at raw
  rw [Nat.mul_assoc] at raw
  have divided := Nat.le_of_mul_le_mul_left raw cp
  have left : g + 1 ≤ g + q + 1 := by omega
  have right : q + 1 ≤ g + q + 1 := by omega
  have sum := Nat.add_le_add (Nat.mul_le_mul_left (t^4) left) (Nat.mul_le_mul_left (t^2) right)
  have finished : e * J ≤ (t^4 + t^2) * (g + q + 1) + V :=
    divided.trans (Nat.add_le_add_right (sum.trans_eq (by ring)) _)
  simpa only [colorScale,C,t,g,q,V,J,Nat.add_assoc] using finished

end ProperBand
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.PhaseSweep.cubic
#print axioms SplaySplit.Perturbed.ProperBand.cubic
#print axioms SplaySplit.Perturbed.ProperBand.absorb
