import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! Sampling keeps two specified labels black and every member of an
intervening set white. The proof counts all finite color assignments. -/
namespace SplayBufferColor
open Finset
noncomputable section
open Classical

private theorem bernoulli (m d : Nat) :
    (m+1)^(d+1) ≤ (m+1)*m^d + d*(m+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have scale:=Nat.mul_le_mul_right (m+1) ih
    have powers:=Nat.pow_le_pow_left (Nat.le_succ m) d
    simp only [Nat.pow_succ] at scale ⊢
    nlinarith [Nat.mul_le_mul_left (m+1) powers]

private theorem half_power {m d : Nat} (wide : 2*d≤m+1) :
    (m+1)^d ≤ 2*m^d := by
  have b:=bernoulli m d
  rw [Nat.pow_succ] at b
  have t:=Nat.mul_le_mul_right ((m+1)^d) wide
  nlinarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def survival (q : Nat) (u v : ι) (W : Finset ι) : Finset (ι → Fin (2*q+3)) :=
  Fintype.piFinset fun i =>
    if i∈({u,v}:Finset ι) then {0}
    else if i∈W then Finset.univ.erase 0 else Finset.univ

theorem survives_iff {q : Nat} {u v : ι} {W : Finset ι} {c : ι → Fin (2*q+3)}
    (xu : u∉W) (xv : v∉W) :
    c∈survival q u v W ↔ c u=0 ∧ c v=0 ∧ ∀w∈W,c w≠0 := by
  simp only [survival,Fintype.mem_piFinset]
  constructor
  · intro all
    refine ⟨by simpa using all u,by simpa using all v,?_⟩
    intro w wm
    have n1 : w≠u:=fun h=>xu (h ▸ wm)
    have n2 : w≠v:=fun h=>xv (h ▸ wm)
    simpa [n1,n2,wm] using all w
  · rintro ⟨a,b,white⟩ i
    by_cases iu : i=u
    · subst i; simp [a]
    by_cases iv : i=v
    · subst i; simp [b]
    by_cases w : i∈W <;> simp [iu,iv,w,white]

theorem survival_size (q : Nat) (u v : ι) (W : Finset ι)
    (diff : u≠v) (xu : u∉W) (xv : v∉W) (width : W.card≤q) :
    Fintype.card (ι → Fin (2*q+3)) ≤
      2*(2*q+3)^2*(survival q u v W).card := by
  let A : Finset ι:={u,v}
  let U : Finset ι:=Finset.univ
  let B:=U\A
  have two : A.card=2:=by simp [A,diff]
  have inB : W⊆B:=by
    intro w wm
    have n1 : w≠u:=fun h=>xu (h ▸ wm)
    have n2 : w≠v:=fun h=>xv (h ▸ wm)
    simp [B,U,A,n1,n2]
  have n : Fintype.card ι=(B\W).card+W.card+2 := by
    have h1:=Finset.card_sdiff_add_card_eq_card inB
    have h2:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    calc
      Fintype.card ι=(univ\A).card+A.card := by simpa using h2.symm
      _ = B.card+2 := by rw [two]
      _ = _ := by rw [h1]
  have eq : (survival q u v W).card =
      (2*q+2)^W.card * (2*q+3)^(B\W).card := by
    rw [survival,Fintype.card_piFinset]
    have cells (i:ι) :
        (if i∈A then ({0}:Finset (Fin (2*q+3))) else if i∈W then univ.erase 0 else univ).card =
        if i∈A then 1 else if i∈W then 2*q+2 else 2*q+3 := by
      by_cases ia : i∈A <;> by_cases iw : i∈W <;>
        simp [ia,iw,Finset.card_erase_of_mem]
    change (∏i,(if i∈A then ({0}:Finset (Fin (2*q+3))) else if i∈W then univ.erase 0 else univ).card)=_
    simp_rw [cells]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one,one_mul]
    have Bs : univ.filter (fun i=>i∉A)=B:=by ext i; simp [B,U]
    rw [Bs,Finset.prod_ite]
    have wk : B.filter (fun i=>i∈W)=W:=by ext i; simp [and_iff_right_of_imp (fun h=>inB h)]
    have ek : B.filter (fun i=>i∉W)=B\W:=by ext i; simp
    rw [wk,ek]; simp
  have half:= half_power (m:=2*q+2) (d:=W.card) (by omega)
  rw [Fintype.card_fun,Fintype.card_fin,n,eq,Nat.pow_add,Nat.pow_add]
  have half' : (2*q+3)^W.card≤2*(2*q+2)^W.card:=by
    simpa only [show 2*q+2+1=2*q+3 by omega] using half
  calc
    _=((2*q+3)^2*(2*q+3)^(B\W).card)*(2*q+3)^W.card := by ring
    _ ≤ ((2*q+3)^2*(2*q+3)^(B\W).card)*(2*(2*q+2)^W.card) := Nat.mul_le_mul_left _ half'
    _ = _ := by ring

/-- If every coloring exposes at most M labels, then at most O(q²M)
labels can be present before a coloring is chosen. -/
theorem average {α : Type} [DecidableEq α] (q : Nat) (sites : Finset α)
    (u v : α→ι) (holes : α→Finset ι) (M : Nat)
    (distinct : ∀i∈sites,u i≠v i)
    (separate : ∀i∈sites,u i∉holes i ∧ v i∉holes i)
    (short : ∀i∈sites,(holes i).card≤q)
    (bounded : ∀color : ι→Fin (2*q+3),
      (sites.filter (fun i=>color∈survival q (u i) (v i) (holes i))).card≤M) :
    sites.card≤2*(2*q+3)^2*M := by
  classical
  let n:=Fintype.card (ι → Fin (2*q+3))
  let r:=2*(2*q+3)^2
  let chosen (i:α):=survival q (u i) (v i) (holes i)
  have bill : ∑i∈sites,(chosen i).card ≤ n*M := by
    calc
      _=∑i∈sites,∑color:ι→Fin (2*q+3), if color∈chosen i then 1 else 0 := by simp
      _=∑color:ι→Fin (2*q+3),∑i∈sites,if color∈chosen i then 1 else 0 := Finset.sum_comm
      _≤∑_:ι→Fin (2*q+3),M := by
        apply Finset.sum_le_sum; intro color _
        simpa using bounded color
      _=n*M := by simp [n]
  have positive : 0<n:=Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    n*sites.card=∑_∈sites,n := by simp [Nat.mul_comm]
    _≤∑i∈sites,r*(chosen i).card := Finset.sum_le_sum (fun i m=>
      survival_size q _ _ _ (distinct i m) (separate i m).1 (separate i m).2 (short i m))
    _=r*(∑i∈sites,(chosen i).card) := by rw [Finset.mul_sum]
    _≤r*(n*M):=Nat.mul_le_mul_left _ bill
    _=n*(2*(2*q+3)^2*M):=by dsimp [r]; ring

end
end SplayBufferColor
