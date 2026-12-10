module
public import TraversalDS.Rectangle
import all TraversalDS.Formations
import all TraversalDS.Recurrence
import all Solution.Ackermann

/-! The sharp order-three rate for four disjoint two-name formations.
Middle names have multiplicity one instead of two in the quotient
recurrence. The rectangle retains a unit coefficient on its full width. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset SplayTree Solution.Ackermann
noncomputable section
variable {β : Type} [LinearOrder β] (M : Matrix β)

private theorem earlier_one (h : M.Safe 2) (c : β) (mc : c∈M.cols) :
    (M.names.filter (fun x=>M.hit x c ∧ M.Earlier x c)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x mx y my
  by_contra ne
  obtain ⟨xm,xh,⟨a,am,al,ah⟩⟩ := Finset.mem_filter.mp mx
  obtain ⟨ym,yh,⟨b,bm,bl,bh⟩⟩ := Finset.mem_filter.mp my
  have w : M.Word x y [(a,b),(c,c)] := by
    constructor
    · simp [before_iff,al,bl]
    · intro p mp
      rcases List.mem_cons.mp mp with rfl|tail
      · exact ⟨⟨xm,am,ah⟩,⟨ym,bm,bh⟩⟩
      · obtain rfl := List.mem_singleton.mp tail
        exact ⟨⟨xm,mc,xh⟩,⟨ym,mc,yh⟩⟩
  simpa using h x y ne _ w

theorem two (h : M.Safe 2) : M.Tariff 1 1 := by
  let F := M.First
  let D := fun x c=>M.hit x c ∧ M.Earlier x c
  have first := M.row_count_le F 1 (fun x _=>M.first_one x)
  have other := Finset.sum_le_sum (fun c (mc : c∈M.cols)=>M.earlier_one h c mc)
  have total := Finset.sum_le_sum (s:=M.cols) (fun c (_ : c∈M.cols)=>show
    (M.colNames c).card ≤ (M.names.filter (fun x=>F x c)).card+(M.names.filter (fun x=>D x c)).card from by
    have sub : M.colNames c ⊆ (M.names.filter (fun x=>F x c))∪(M.names.filter (fun x=>D x c)) := by
      intro x hx
      obtain ⟨xm,hit⟩ := Finset.mem_filter.mp hx
      simp only [Finset.mem_union,Finset.mem_filter,F,D,First];tauto
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _))
  change (∑c∈M.cols,(M.names.filter (fun x=>D x c)).card) ≤ _ at other
  simp only [Finset.sum_add_distrib] at total
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one,Nat.one_mul] at first other
  unfold Tariff mass
  omega

namespace Grouping
variable {M} (Q : Grouping M)

/-- For four-formations a single occurrence per middle name in the
quotient pays the column-independent term of the interior estimate. -/
theorem four_precise (safe : M.Safe 4) (A D S T B V U : Nat)
    (loc : ∀i∈Q.labels,(Q.on (Q.locals i) i).Tariff A D)
    (first : ∀i∈Q.labels,(Q.on (Q.starts i) i).Tariff S T)
    (last : ∀i∈Q.labels,(Q.on (Q.ends i) i).Tariff S T)
    (upper : Q.coarse.mass≤B*Q.globalNames.card+V)
    (name : 2*S+B≤A) (column : (D+2*T+1)*M.cols.card+V≤U) :
    M.mass≤A*M.names.card+U := by
  have full := Q.split_mass
  have le := Q.sum_tariff Q.locals A D loc
  have fe := Q.sum_tariff Q.starts S T first
  have ee := Q.sum_tariff Q.ends S T last
  have me := Q.sum_tariff Q.mids 1 1 (fun i _=>(Q.on (Q.mids i) i).two (Q.safe_mid safe (by decide) i))
  have ss := Nat.mul_le_mul_left S Q.starts_census
  have es := Nat.mul_le_mul_left S Q.ends_census
  have ms := Q.middle_census
  have lp := Nat.mul_le_mul_left A Q.local_census
  have gp := Nat.mul_le_mul_right Q.globalNames.card name
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at lp gp me column
  omega

end Grouping

def StageFour (k j : Nat) := ∀{β : Type} [LinearOrder β] (M : Matrix β),
  M.cols.card≤(ackermann (k+1) j)^2 → M.Safe 4 → M.Tariff (16+4*k) (12*(k+j))

private theorem four_base (j : Nat) (jp : 1≤j) : StageFour 0 j := by
  intro β ord M size safe
  have b : M.cols.card≤2^(2*j) := by
    change M.cols.card≤(2^j)^2 at size
    simpa [←pow_mul,Nat.mul_comm] using size
  apply tariff_mono ((binary (2*j) M b).1 safe) (by omega) (by omega)

private theorem four_reset (k : Nat) (old : StageFour k 2) : StageFour (k+1) 1 := by
  intro β ord M size safe
  rw [ack_step_col1 (i:=k+1) (by omega)] at size
  exact tariff_mono (old M size safe) (by omega) (by omega)

private theorem linear_start (k : Nat) : k+4≤ackermann (k+2) 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have grow := ack_col1_double (k+2) (by omega)
    rw [show k+1+2=k+2+1 by omega]
    omega

private theorem four_step (k j : Nat) (jp : 1≤j) (inner : StageFour (k+1) j)
    (outer : ∀t,1≤t→StageFour k t) : StageFour (k+1) (j+1) := by
  intro β ord M size safe
  let w := ackermann (k+2) j
  have big : k+4≤w := (linear_start k).trans ((ack_strictMono_j _).monotone jp)
  have ws : 0<w^2 := Nat.pow_pos (by omega)
  by_cases narrow : M.cols.card≤w^2
  · exact tariff_mono (inner M narrow safe) le_rfl (by omega)
  let Q := M.uniform (w^2)
  have small (i : Nat) : (Q.band i).card≤w^2 := M.uniform_cols ws i
  have step : ackermann (k+2) (j+1) = ackermann (k+1) w := ack_step_succ (by omega) jp
  rw [step] at size
  have width := (M.uniform_labels (w^2)).trans size
  have price := outer w (by omega) Q.coarse width (Q.safe_coarse safe)
  change Q.coarse.mass≤(16+4*k)*Q.globalNames.card+12*(k+w)*Q.labels.card at price
  have av := M.uniform_area ws
  change Q.labels.card*w^2≤M.cols.card+w^2 at av
  have area : Q.labels.card*w^2≤2*M.cols.card := by omega
  have smallCoeff : 4*(k+w)≤w^2 := by nlinarith [sq_nonneg ((w:ℤ)-4)]
  have fee : 12*(k+w)*Q.labels.card≤6*M.cols.card := calc
    _ = 3*(Q.labels.card*(4*(k+w))) := by ring
    _ ≤ 3*(Q.labels.card*w^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ smallCoeff)
    _ ≤ 3*(2*M.cols.card) := Nat.mul_le_mul_left _ area
    _ = _ := by ring
  have cost := Q.four_precise safe (16+4*(k+1)) (12*(k+1+j)) 2 1 (16+4*k) (6*M.cols.card)
    (12*(k+1+(j+1))*M.cols.card)
    (fun i _ => inner _ (small i) (Q.safe_local safe i))
    (fun i _ => by simpa [Tariff] using (Q.on (Q.starts i) i).three (Q.safe_start safe (by decide) i))
    (fun i _ => by simpa [Tariff] using (Q.on (Q.ends i) i).three (Q.safe_end safe (by decide) i))
    (price.trans (Nat.add_le_add_left fee _)) (by omega) (by
      rw [←Nat.add_mul];apply Nat.mul_le_mul_right;omega)
  exact cost

theorem four_stages (k : Nat) : ∀j,1≤j→StageFour k j := by
  induction k with
  | zero => exact four_base
  | succ k ih =>
    intro j p
    cases j with
    | zero => omega
    | succ j =>
      induction j with
      | zero => exact four_reset k (ih 2 (by decide))
      | succ j hx => exact four_step k (j+1) (by omega) (hx (by omega)) ih

theorem four_diagonal (u : Nat) (m : M.cols.card≤u) (safe : M.Safe 4) :
    M.Tariff (16+4*alpha0 u) (12*alpha0 u) := by
  let s := alpha0 u
  have pos : 1≤s := (invAck_spec u).1
  have top := (invAck_spec u).2.1
  have eq : s-1+1=s := by omega
  have ap : 1≤ackermann s 1 := (by have := ack_ge_two_mul s 1 (by decide);omega)
  have wide : M.cols.card≤(ackermann (s-1+1) 1)^2 := by
    rw [eq]
    exact (m.trans top).trans (by simpa only [pow_one] using Nat.pow_le_pow_right ap (by decide : 1≤2))
  have st := four_stages (s-1) 1 (by decide) M wide safe
  exact tariff_mono st (by change 16+4*(s-1)≤16+4*s;omega) (by rw [eq])

theorem four_rectangle (safe : M.Safe 4) :
    M.mass≤M.cols.card+(18+64*alpha0 (4*M.names.card+1))*M.names.card := by
  let Q := M.tipGroups
  let a := alpha0 (4*M.names.card+1)
  by_cases empty : M.names.card=0
  · have h:=M.trivial_area;rw [empty,Nat.zero_mul] at h;omega
  have small : Q.labels.card≤5*M.names.card := M.tip_groups_count.trans (by omega)
  have high := Q.coarse.four_diagonal _ M.tip_groups_count (Q.safe_coarse safe)
  change Q.coarse.mass ≤ (16+4*a)*Q.globalNames.card+(12*a)*Q.labels.card at high
  have n := Nat.mul_le_mul_left (16+4*a) (Finset.card_le_card Q.global_sub)
  have m := Nat.mul_le_mul_left (12*a) small
  have maxCost : Q.coarse.mass≤0*Q.globalNames.card+(16+64*a)*M.names.card := calc
    _ ≤ (16+4*a)*M.names.card+(12*a)*(5*M.names.card) := high.trans (Nat.add_le_add n m)
    _ = _ := by ring
  have total := Q.four_precise safe 2 0 1 0 0 ((16+64*a)*M.names.card)
    (M.cols.card+(16+64*a)*M.names.card)
    (fun i _ => local_cost i) (fun i _ => tip_first M i) (fun i _ => tip_last M i) maxCost
    (by decide) (by simp)
  change _≤M.cols.card+(18+64*a)*M.names.card
  calc _ ≤ _ := total
       _ = _ := by ring
where
  local_cost (i : Nat) : (M.tipGroups.on (M.tipGroups.locals i) i).Tariff 2 0 :=
    tariff_mono (M:=M.tipGroups.on (M.tipGroups.locals i) i) (tip_local M i) (by decide) le_rfl

#print axioms four_rectangle
end
end TraversalDS.Matrix
