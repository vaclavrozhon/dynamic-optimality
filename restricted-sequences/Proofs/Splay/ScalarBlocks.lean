import Splay.ScalarLedger

/-! Static rank blocks and their order-statistic proxies. The rightmost slot
stores the smallest extent, so every slot strictly after a block's rightmost
proxy belongs to a strictly later old block. -/
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section

structure Partition (n : ℕ) where
  size : ℕ
  slots : ℕ
  npos : 0<n
  sizePos : 0<size
  slotsPos : 0<slots

namespace Partition
variable {n : ℕ} (D : Partition n)

def blocks := (n-1)/D.size+1
def total := D.blocks*D.slots

def group (j : Fin n) := j.val / D.size
def block (j : Fin D.total) := j.val / D.slots
def level (j : Fin D.total) := D.slots-j.val%D.slots

theorem group_lt (j : Fin n) : D.group j<D.blocks := by
  have := Nat.div_le_div_right (show j.val≤n-1 by omega) (c:=D.size)
  unfold group blocks; omega

theorem block_lt (j : Fin D.total) : D.block j<D.blocks := by
  apply (Nat.div_lt_iff_lt_mul D.slotsPos).mpr
  exact j.isLt

theorem groups_mono : Monotone D.group := fun _ _ lt=>Nat.div_le_div_right lt
theorem blocks_mono : Monotone D.block := fun _ _ lt=>Nat.div_le_div_right lt

theorem group_lt_key {a b : Fin n} (lt : D.group a<D.group b) : a<b := by
  by_contra h
  exact (not_le_of_gt lt) (D.groups_mono (le_of_not_gt h))

theorem block_lt_key {a b : Fin D.total} (lt : D.block a<D.block b) : a<b := by
  by_contra h
  exact (not_le_of_gt lt) (D.blocks_mono (le_of_not_gt h))

def first (g : ℕ) (ok : g<D.blocks) : Fin n :=
  ⟨g*D.size,by
    have h : g≤(n-1)/D.size := by unfold blocks at ok; omega
    have b := (Nat.le_div_iff_mul_le D.sizePos).mp h; have := D.npos; omega⟩

theorem first_le (j : Fin n) :
    D.first (D.group j) (D.group_lt j)≤j := Nat.div_mul_le_self .. 

def proxy (g : ℕ) (ok : g<D.blocks) (r : ℕ) (low : 0<r) (high : r≤D.slots) : Fin D.total :=
  ⟨g*D.slots+(D.slots-r),by
    have lt : g*D.slots+(D.slots-r)<(g+1)*D.slots := by
      rw [Nat.add_mul]; simp; omega
    exact lt_of_lt_of_le lt (Nat.mul_le_mul_right _ ok)⟩

@[simp] theorem block_proxy {g r} {ok : g<D.blocks} {low : 0<r} {high : r≤D.slots} :
    D.block (D.proxy g ok r low high)=g := by
  unfold block proxy; dsimp
  rw [Nat.mul_comm g D.slots,Nat.mul_add_div D.slotsPos, Nat.div_eq_of_lt (by omega : D.slots-r<D.slots)]
  omega

@[simp] theorem level_proxy {g r} {ok : g<D.blocks} {low : 0<r} {high : r≤D.slots} :
    D.level (D.proxy g ok r low high)=r := by
  unfold level proxy; dsimp
  rw [Nat.mul_comm g D.slots,Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : D.slots-r<D.slots)]
  omega

def last (p : Fin n) := D.proxy (D.group p) (D.group_lt p) 1 (by decide) D.slotsPos

@[simp] theorem block_last (p : Fin n) : D.block (D.last p)=D.group p := D.block_proxy
@[simp] theorem level_last (p : Fin n) : D.level (D.last p)=1 := D.level_proxy

theorem after_last {p : Fin n} {j : Fin D.total} (later : D.last p<j) :
    D.group p<D.block j := by
  apply (Nat.le_div_iff_mul_le D.slotsPos).mpr
  have old := later
  change D.group p*D.slots+(D.slots-1)<j.val at old
  rw [Nat.succ_mul]; have := D.slotsPos; omega

def state (D : Partition n) (A : Field n) (t g u : ℕ) : Finset (Fin n) := by
  classical exact univ.filter (fun j=>D.group j=g ∧ A.seen t j u)

@[simp] theorem mem_state {A : Field n} {t g u : ℕ} {j : Fin n} :
    j∈D.state A t g u ↔ D.group j=g ∧ A.seen t j u := by classical simp [state]

theorem state_up {A : Field n} {t g u v : ℕ} (uv : u≤v) :
    D.state A t g u ⊆ D.state A t g v := fun _ h=>
  D.mem_state.mpr ⟨(D.mem_state.mp h).1,A.upper _ _ uv (D.mem_state.mp h).2⟩

theorem state_later {A : Field n} {t g u : ℕ} :
    D.state A (t+1) g u ⊆ D.state A t g u := fun _ h=>
  D.mem_state.mpr ⟨(D.mem_state.mp h).1,A.later _ _ _ (D.mem_state.mp h).2⟩

def field (A : Field n) : Field D.total where
  coord j := A.coord (D.first (D.block j) (D.block_lt j))
  sorted := fun _ _ le=>A.sorted (Nat.mul_le_mul_right _ (D.blocks_mono le))
  seen t j u := D.level j≤(D.state A t (D.block j) u).card
  upper := fun _ _ _ _ le h=>le_trans h (card_le_card (D.state_up le))
  later := fun _ _ _ h=>le_trans h (card_le_card D.state_later)

theorem last_coord {A : Field n} (p : Fin n) :
    (D.field A).coord (D.last p)≤A.coord p := by
  change A.coord (D.first _ _)≤_
  apply A.sorted
  simpa only [block_last] using D.first_le p

theorem proxy_ext {i j : Fin D.total} (b : D.block i=D.block j) (r : D.level i=D.level j) : i=j := by
  apply Fin.ext
  have bi := D.slotsPos
  have ri := Nat.mod_lt i.val bi; have rj := Nat.mod_lt j.val bi
  unfold level at r; unfold block at b
  have rem : i.val%D.slots=j.val%D.slots := by omega
  calc
    _ = i.val%D.slots+D.slots*(i.val/D.slots) := (Nat.mod_add_div ..).symm
    _ = _ := by rw [rem,b,Nat.mod_add_div]

theorem level_pos (i : Fin D.total) : 0<D.level i := by
  have := Nat.mod_lt i.val D.slotsPos; unfold level; omega

end Partition
end
end DequeSplay.ScalarMatching

