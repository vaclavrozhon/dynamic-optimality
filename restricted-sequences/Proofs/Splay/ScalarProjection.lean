import Splay.ScalarDepth

/-! A cross-block loss raises the last currently eligible order statistic
in its receiving block. The common-cut condition is hereditary. -/
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
namespace Partition
variable {n d t h : ℕ} {A : Field n} (D : Partition n) (B : Batch A d t h)

def amount (i : Fin h) := (D.state A t (D.group (B.z i)) B.u).card

theorem z_present (i : Fin h) : B.z i∈D.state A t (D.group (B.z i)) B.u :=
  D.mem_state.mpr ⟨rfl,B.zSeen i⟩

theorem amount_pos (i : Fin h) : 0<D.amount B i := Finset.card_pos.mpr ⟨_,D.z_present B i⟩

structure Eligible (i : Fin h) : Prop where
  cross : D.group (B.p i)<D.group (B.z i)
  threshold : B.u≤(D.field A).coord (D.last (B.p i))
  few : D.amount B i≤D.slots

def loser (i : Fin h) (good : D.Eligible B i) : Fin D.total :=
  D.proxy _ (D.group_lt (B.z i)) _ (D.amount_pos B i) good.few

@[simp] theorem loser_block {i} (g : D.Eligible B i) : D.block (D.loser B i g)=D.group (B.z i) :=
  D.block_proxy

@[simp] theorem loser_level {i} (g : D.Eligible B i) : D.level (D.loser B i g)=D.amount B i :=
  D.level_proxy

theorem winner_seen (i : Fin h) : (D.field A).seen t (D.last (B.p i)) B.u := by
  change D.level _≤(D.state A t (D.block _) _).card
  rw [D.block_last,D.level_last]
  exact Finset.card_pos.mpr ⟨_,D.mem_state.mpr ⟨rfl,B.pSeen i⟩⟩

theorem loser_seen {i} (g : D.Eligible B i) : (D.field A).seen t (D.loser B i g) B.u := by
  change D.level _≤(D.state A t (D.block _) _).card
  rw [D.loser_block,D.loser_level]; rfl

theorem no_middle (i : Fin h) {group : ℕ} (after : D.group (B.p i)<group) :
    D.state A t group ((D.field A).coord (D.last (B.p i))) ⊆ D.state A t group B.u := by
  intro old hidden
  obtain ⟨eq,small⟩ := D.mem_state.mp hidden
  have outer := D.group_lt_key (eq ▸ after)
  exact D.mem_state.mpr ⟨eq,B.clean i old outer (A.upper _ _ (D.last_coord _) small)⟩

theorem winner_clean (i : Fin h) {j : Fin D.total} (later : D.last (B.p i)<j)
    (active : (D.field A).seen t j ((D.field A).coord (D.last (B.p i)))) :
    (D.field A).seen t j B.u :=
  active.trans (Finset.card_le_card (D.no_middle B i (D.after_last later)))

theorem loser_moved {i} (g : D.Eligible B i) :
    ¬(D.field A).seen (t+1) (D.loser B i g) ((D.field A).coord (D.last (B.p i))) := by
  let group := D.group (B.z i)
  let co := (D.field A).coord (D.last (B.p i))
  let before := D.state A t group B.u
  let after := D.state A (t+1) group co
  have sub : after⊆before := Finset.Subset.trans D.state_later (D.no_middle B i g.cross)
  have lost : B.z i∉after := fun m=>B.moved i (A.upper _ _ (D.last_coord _) (D.mem_state.mp m).2)
  have strict : after⊂before := Finset.ssubset_iff_of_subset sub |>.mpr ⟨B.z i,D.z_present B i,lost⟩
  have decrease := Finset.card_lt_card strict
  change ¬D.level _≤(D.state A (t+1) (D.block _) co).card
  rw [D.loser_level,D.loser_block]
  exact not_le_of_gt decrease

theorem separated {i j : Fin h} (ig : D.Eligible B i) (ij : i<j) :
    D.loser B i ig<D.last (B.p j) := by
  classical
  have order := B.apart i j ij
  have blocks := D.groups_mono order.le
  rcases lt_or_eq_of_le blocks with lt|eq
  · exact D.block_lt_key (by simpa using lt)
  · have two : 1<D.amount B i := by
      apply Finset.one_lt_card.mpr
      exact ⟨_,D.z_present B i,_,D.mem_state.mpr ⟨eq.symm,B.pSeen j⟩,order.ne⟩
    change D.group (B.z i)*D.slots+(D.slots-D.amount B i) <
      D.group (B.p j)*D.slots+(D.slots-1)
    rw [eq]; have bound := ig.few; omega

/-- The selected old pairs are transferred, in order, to one new batch.
No thinning is necessary even when adjacent losing/winning blocks coincide:
then they are witnessed by at least two different eligible block members. -/
def transfer (S : Finset (Fin h)) (good : ∀i∈S,D.Eligible B i) {dd : ℕ}
    (tall : d*h≤dd*S.card) : Batch (D.field A) dd t S.card where
  u := B.u
  p i := D.last (B.p (S.orderEmbOfFin rfl i))
  z i := D.loser B (S.orderEmbOfFin rfl i) (good _ (Finset.orderEmbOfFin_mem ..))
  az i := D.block_lt_key (by simp; exact (good _ (Finset.orderEmbOfFin_mem ..)).cross)
  apart _ _ ij := D.separated B _ ((S.orderEmbOfFin rfl).strictMono ij)
  low i := (good _ (Finset.orderEmbOfFin_mem ..)).threshold
  pSeen i := D.winner_seen B _
  zSeen i := D.loser_seen B _
  moved i := D.loser_moved B _
  clean i _ lt active := D.winner_clean B _ lt active
  shallow i := (D.last_depth _ _ (A.upper _ _ (B.low _) (B.pSeen _))).trans ((B.shallow _).trans tall)

end Partition
end
end DequeSplay.ScalarMatching

