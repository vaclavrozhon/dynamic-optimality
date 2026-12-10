import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! A static order with monotone threshold membership. Auxiliary coordinates
may tie. A batch prescribes disjoint ordered pairs and a common threshold.
The interface works for the native subtree minima and for the block proxies. -/
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section

structure Field (n : ℕ) where
  coord : Fin n → ℕ
  sorted : Monotone coord
  seen : ℕ → Fin n → ℕ → Prop
  upper : ∀ t j, Monotone (seen t j)
  later : ∀ t j a, seen (t+1) j a → seen t j a

namespace Field
variable {n : ℕ}

def cone (A : Field n) (t : ℕ) (p : Fin n) : Finset (Fin n) := by
  classical exact univ.filter (fun j=>p≤j ∧ A.seen t j (A.coord p))

def depth (A : Field n) (t : ℕ) (p : Fin n) := (A.cone t p).card

@[simp] theorem mem_cone {A : Field n} {t p j} : j∈A.cone t p ↔ p≤j ∧ A.seen t j (A.coord p) := by
  classical simp [cone]

theorem cone_decreases (A : Field n) (t : ℕ) (p : Fin n) : A.cone (t+1) p ⊆ A.cone t p :=
  fun _ m=>mem_cone.mpr ⟨(mem_cone.mp m).1,A.later _ _ _ (mem_cone.mp m).2⟩

theorem depth_decreases (A : Field n) (t : ℕ) (p : Fin n) : A.depth (t+1) p≤A.depth t p :=
  card_le_card (A.cone_decreases t p)

end Field

structure Batch {n : ℕ} (A : Field n) (d t h : ℕ) where
  u : ℕ
  p : Fin h → Fin n
  z : Fin h → Fin n
  az : ∀i, p i<z i
  apart : ∀i j, i<j → z i<p j
  low : ∀i, u≤A.coord (p i)
  pSeen : ∀i, A.seen t (p i) u
  zSeen : ∀i, A.seen t (z i) u
  moved : ∀i, ¬A.seen (t+1) (z i) (A.coord (p i))
  clean : ∀i j, p i<j → A.seen t j (A.coord (p i)) → A.seen t j u
  shallow : ∀i, A.depth t (p i)≤d*h

namespace Batch
variable {n d t h : ℕ} {A : Field n} (B : Batch A d t h)
include B

theorem pStrict : StrictMono B.p :=
  fun i j lt=>lt_trans (B.az i) (B.apart i j lt)

theorem zStrict : StrictMono B.z :=
  fun i j lt=>lt_trans (B.apart i j lt) (B.az j)

theorem lost {i j : Fin h} (ij : i≤j) :
    B.z j ∈ A.cone t (B.p i) \ A.cone (t+1) (B.p i) := by
  classical
  apply mem_sdiff.mpr
  have ordered := B.pStrict.monotone ij
  refine ⟨Field.mem_cone.mpr ⟨le_trans ordered (B.az j).le,A.upper _ _ (B.low i) (B.zSeen j)⟩,?_⟩
  intro m
  exact B.moved j (A.upper _ _ (A.sorted ordered) (Field.mem_cone.mp m).2)

theorem lost_count (i : Fin h) :
    h-i.val≤A.depth t (B.p i)-A.depth (t+1) (B.p i) := by
  classical
  let sel : Finset (Fin h) := Finset.Ici i
  have sub : sel.image B.z ⊆ A.cone t (B.p i) \ A.cone (t+1) (B.p i) := by
    intro k hk
    obtain ⟨j,m,rfl⟩ := mem_image.mp hk
    exact B.lost (Finset.mem_Ici.mp m)
  have bound := card_le_card sub
  rw [Finset.card_image_of_injective _ B.zStrict.injective,
    Finset.card_sdiff_of_subset (A.cone_decreases _ _)] at bound
  simpa [sel,Field.depth] using bound

end Batch
end
end DequeSplay.ScalarMatching

