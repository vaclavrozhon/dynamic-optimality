import Splay.SummableResidentVolume
import Splay.PassiveExit

/-! Sparse clocks for actual exceptional transitions. A large exposed
population pays its row using its literal cardinality, even when few
positions were matched on that row. -/
namespace DequeSplay.Relaxed.Trace.Summable
open Finset Forest
noncomputable section
open Classical
variable {κ : Nat}

def largeDates (H : Trace κ) (p L : Nat) :=
  (range H.n).filter (fun t=>L≤(liveResidents H p t).card)

theorem large_price (H : Trace κ) (p L : Nat) :
    L*(largeDates H p L).card ≤ residentVolume H p := by
  calc
    _ = ∑_t∈largeDates H p L,L := by simp [Nat.mul_comm]
    _ ≤ ∑t∈largeDates H p L,(liveResidents H p t).card :=
      sum_le_sum (fun _ h=>(mem_filter.mp h).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

theorem separated_dates {α : Type} [DecidableEq α] (A : Finset α) (day : α→Nat)
    (guards : Finset Nat)
    (same : ∀x∈A,∀y∈A,day x=day y→x=y)
    (sep : ∀x∈A,∀y∈A,day x<day y→∃u∈guards,day x<u ∧ u<day y) :
    A.card≤guards.card+1 := by
  let fee (x : α):=(guards.filter (· < day x)).card
  have strict (x) (xm : x∈A) (y) (ym : y∈A) (order : day x<day y) : fee x<fee y := by
    obtain ⟨u,ug,xu,uy⟩:=sep x xm y ym order
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (s₁:=guards.filter (· < day x)) (s₂:=guards.filter (· < day y)) ?_ |>.2 ?_
    · intro v vm
      obtain ⟨vg,vx⟩:=mem_filter.mp vm
      exact mem_filter.mpr ⟨vg,vx.trans order⟩
    · exact ⟨u,mem_filter.mpr ⟨ug,uy⟩,fun h=>Nat.lt_asymm xu (mem_filter.mp h).2⟩
  have inject:=Finset.card_le_card_of_injOn (s:=A) (t:=range (guards.card+1)) fee (by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset ..)))) (by
    intro x xm y ym eq
    rcases Nat.lt_trichotomy (day x) (day y) with less|eqDay|more
    · exact ((strict x xm y ym less).ne eq).elim
    · exact same x xm y ym eqDay
    · exact ((strict y ym x xm more).ne eq.symm).elim)
  simpa using inject

theorem small_losses {H : Trace κ} {s : Nat} {seed : List Nat} (F : Cohort.Follow H s seed)
    (L : Nat) (E : Finset Nat) (day : Nat→Nat)
    (info : ∀y∈E,s≤day y ∧ day y<H.n ∧ y∈F.members (day y) ∧ (F.members (day y)).length≤L) :
    E.card≤L := by
  rcases E.eq_empty_or_nonempty with rfl|ne
  · simp
  let T:=E.image day
  have nt : T.Nonempty:=ne.image day
  obtain ⟨y,ym,eq⟩:=Finset.mem_image.mp (Finset.min'_mem _ nt)
  have early:=info y ym
  have sub : E⊆(F.members (day y)).toFinset := by
    intro z zm
    have later:=info z zm
    have before : day y≤day z := eq ▸ Finset.min'_le T (day z) (Finset.mem_image_of_mem _ zm)
    exact List.mem_toFinset.mpr ((F.shrinks early.1 before later.2.1.le).subset later.2.2.1)
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans early.2.2.2)

theorem stolen_count {H : Trace κ} {p : Nat}
    (F : Cohort.Follow H (p+1) (Cohort.names H p p)) (L : Nat) (E : Finset Nat) (day : Nat→Nat)
    (info : ∀y∈E,p<day y ∧ day y<H.n ∧ y∈F.members (day y) ∧ H.op (day y)=.shift y ∧ L≤(F.members (day y)).length) :
    E.card≤(largeDates H p L).card+1 := by
  apply separated_dates E day (largeDates H p L)
  · intro x xm y ym eq
    have a:=(info x xm).2.2.2.1
    have b:=(info y ym).2.2.2.1
    rw [eq,b] at a
    exact (Op.shift.inj a).symm
  · intro x xm y ym order
    obtain ⟨px,tx,fx,opx,_⟩:=info x xm
    obtain ⟨py,ty,fy,opy,large⟩:=info y ym
    obtain ⟨u,xu,uy,active,pos⟩:=Cohort.two_promotions_need_win F px order ty opx opy fx fy
    have pu:=px.trans xu
    have valid:=uy.trans ty
    have higher := (F.shrinks pu uy.le ty.le).length_le
    exact ⟨u,mem_filter.mpr ⟨mem_range.mpr valid,large.trans (higher.trans (visible_billed F pu valid active pos))⟩,xu,uy⟩

#print axioms stolen_count
end
end DequeSplay.Relaxed.Trace.Summable
