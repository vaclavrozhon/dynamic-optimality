import Splay.ScalarProjection

/-! A shallow batch loses at most one cross-link at the threshold. Cross
links into crowded receiver blocks have disjoint pools inside one cone. -/
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
namespace Partition
variable {n d t h : ℕ} {A : Field n} (D : Partition n) (B : Batch A d t h)

@[simp] theorem group_first {g} (ok : g<D.blocks) : D.group (D.first g ok)=g := by
  unfold group first; dsimp
  exact Nat.mul_div_cancel _ D.sizePos

def cross (i : Fin h) : Prop := D.group (B.p i)<D.group (B.z i)

def interior : Finset (Fin h) := univ.filter (fun i=>D.group (B.p i)=D.group (B.z i))

def below : Finset (Fin h) := by
  classical exact univ.filter (fun i=>D.cross B i ∧ (D.field A).coord (D.last (B.p i))<B.u)

def crowded : Finset (Fin h) := by
  classical exact univ.filter (fun i=>D.cross B i ∧ D.slots<D.amount B i)

def kept : Finset (Fin h) := by classical exact univ.filter (D.Eligible B)

@[simp] theorem mem_interior {i} : i∈D.interior B ↔ D.group (B.p i)=D.group (B.z i) := by
  classical simp [interior]

@[simp] theorem mem_below {i} : i∈D.below B ↔ D.cross B i ∧ (D.field A).coord (D.last (B.p i))<B.u := by
  classical simp [below]

@[simp] theorem mem_crowded {i} : i∈D.crowded B ↔ D.cross B i ∧ D.slots<D.amount B i := by
  classical simp [crowded]

@[simp] theorem mem_kept {i} : i∈D.kept B ↔ D.Eligible B i := by classical simp [kept]

theorem ordered_groups {i j : Fin h} (lt : i<j) : D.group (B.z i)≤D.group (B.p j) :=
  D.groups_mono (B.apart i j lt).le

theorem receiver_inj {i j : Fin h} (a : D.cross B i) (b : D.cross B j)
    (eq : D.group (B.z i)=D.group (B.z j)) : i=j := by
  rcases lt_trichotomy i j with lt|eq'|gt
  · exact ((D.ordered_groups B lt).not_gt (eq.symm ▸ b)).elim
  · exact eq'
  · exact ((D.ordered_groups B gt).not_gt (eq ▸ a)).elim

theorem below_cap : (D.below B).card≤1 := by
  apply card_le_one.mpr
  intro i mi j mj
  have rule : ∀{i j}, i∈D.below B → j∈D.below B → ¬i<j := by
    intro i j ci cj lt
    obtain ⟨gap,_⟩ := (D.mem_below B).mp ci
    have failed := ((D.mem_below B).mp cj).2
    have across := lt_of_lt_of_le gap (D.ordered_groups B lt)
    have larger : B.p i<D.first (D.group (B.p j)) (D.group_lt _) :=
      D.group_lt_key (by simpa using across)
    have pos : A.coord (B.p i)≤(D.field A).coord (D.last (B.p j)) := by
      change A.coord _≤A.coord (D.first (D.block _) _)
      simpa only [block_last] using A.sorted larger.le
    exact (not_lt_of_ge ((B.low i).trans pos)) failed
  exact le_antisymm (le_of_not_gt (rule mj mi)) (le_of_not_gt (rule mi mj))

theorem crowd_cap : (D.crowded B).card*D.slots≤d*h := by
  classical
  by_cases hp : h=0
  · subst h; have zero : D.crowded B=∅ := by ext i; exact i.elim0
    simp [zero]
  let rootIdx : Fin h := ⟨0,Nat.pos_of_ne_zero hp⟩
  let pool := fun i : Fin h=>D.state A t (D.group (B.z i)) B.u
  have dis : ∀i∈D.crowded B, ∀j∈D.crowded B, i≠j → Disjoint (pool i) (pool j) := by
    intro i hi j hj ne
    apply disjoint_left.mpr; intro x xi xj
    exact ne (D.receiver_inj B ((D.mem_crowded B).mp hi).1 ((D.mem_crowded B).mp hj).1
      ((D.mem_state.mp xi).1.symm.trans (D.mem_state.mp xj).1))
  have sub : (D.crowded B).biUnion pool ⊆ A.cone t (B.p rootIdx) := by
    intro x m; obtain ⟨i,hi,xi⟩ := mem_biUnion.mp m
    have minIdx : rootIdx ≤ i := Nat.zero_le _
    have groupLt := (D.groups_mono (B.pStrict.monotone minIdx)).trans_lt ((D.mem_crowded B).mp hi).1
    obtain ⟨eq,yes⟩ := D.mem_state.mp xi
    exact Field.mem_cone.mpr ⟨(D.group_lt_key (by rw [eq]; exact groupLt)).le,A.upper _ _ (B.low _) yes⟩
  calc
    _ = ∑_i∈D.crowded B, D.slots := by simp
    _ ≤ ∑i∈D.crowded B, (pool i).card :=
      sum_le_sum (fun i hi=>((D.mem_crowded B).mp hi).2.le)
    _ = ((D.crowded B).biUnion pool).card := (Finset.card_biUnion dis).symm
    _ ≤ A.depth _ _ := card_le_card sub
    _ ≤ d*h := B.shallow rootIdx

theorem cover :
    h≤(D.interior B).card+(D.below B).card+(D.crowded B).card+(D.kept B).card := by
  classical
  let I := D.interior B; let L := D.below B; let C := D.crowded B; let G := D.kept B
  have sub : (univ : Finset (Fin h))⊆I∪L∪C∪G := by
    intro i _
    simp only [mem_union]
    by_cases eq : D.group (B.p i)=D.group (B.z i)
    · exact .inl (.inl (.inl ((D.mem_interior B).mpr eq)))
    have cross : D.cross B i := lt_of_le_of_ne (D.groups_mono (B.az i).le) eq
    by_cases early : (D.field A).coord (D.last (B.p i))<B.u
    · exact .inl (.inl (.inr ((D.mem_below B).mpr ⟨cross,early⟩)))
    by_cases crowd : D.slots<D.amount B i
    · exact .inl (.inr ((D.mem_crowded B).mpr ⟨cross,crowd⟩))
    exact .inr ((D.mem_kept B).mpr ⟨cross,le_of_not_gt early,le_of_not_gt crowd⟩)
  have size := card_le_card sub
  have a := card_union_le I L
  have b := card_union_le (I∪L) C
  have c := card_union_le (I∪L∪C) G
  simp only [card_univ,Fintype.card_fin] at size
  change h≤I.card+L.card+C.card+G.card
  omega

end Partition
end
end DequeSplay.ScalarMatching

