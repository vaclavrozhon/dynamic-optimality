import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! A finite ordered multigraph admits a coloring with at most a 1/q fraction
of monochromatic directed edges. Edges have identities, so parallel
witnesses are counted as often as required. -/

namespace SplayLossSample
open Finset

def monochrome {W : Type*} (wins : Finset W) (g t : W → Nat)
    {q : Nat} (color : Nat → Fin q) : Finset W :=
  wins.filter (fun w => color (g w) = color (t w))

private theorem color_below {W : Type*} (g t : W → Nat)
    (q : Nat) (hq : 0 < q) (n : Nat) (wins : Finset W)
    (bounded : ∀ w ∈ wins, t w < n) (ordered : ∀ w ∈ wins, g w < t w) :
    ∃ color : Nat → Fin q, q * (monochrome wins g t color).card ≤ wins.card := by
  classical
  induction n generalizing wins with
  | zero =>
    have empty : wins = ∅ := eq_empty_iff_forall_notMem.mpr (fun w hw => by
      have := bounded w hw
      omega)
    exact ⟨fun _ => ⟨0,hq⟩,by simp [empty,monochrome]⟩
  | succ n ih =>
    let old := wins.filter (fun w => t w < n)
    let fresh := wins.filter (fun w => ¬ t w < n)
    have hsum : old.card + fresh.card = wins.card := card_filter_add_card_filter_not _
    obtain ⟨color,small⟩ := ih old (fun _ hw => (mem_filter.mp hw).2)
      (fun w hw => ordered w (mem_filter.mp hw).1)
    have tiny : fresh.card < (univ : Finset (Fin q)).card * (fresh.card / q + 1) := by
      simpa using Nat.lt_mul_div_succ fresh.card hq
    obtain ⟨c,_,hc⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul
      (s := fresh) (f := fun w => color (g w)) tiny
    let new : Nat → Fin q := fun u => if u = n then c else color u
    have hf : (monochrome fresh g t new) = fresh.filter (fun w => color (g w) = c) := by
      ext w
      by_cases hw : w ∈ fresh
      · have base := (mem_filter.mp hw).1
        have late := (mem_filter.mp hw).2
        have stop := bounded w base
        have before := ordered w base
        have dt : t w = n := by omega
        have dg : g w ≠ n := by omega
        simp [monochrome,hw,new,dg,dt]
      · simp [monochrome,hw]
    have ho : monochrome old g t new = monochrome old g t color := by
      ext w
      by_cases hw : w ∈ old
      · have dt := (mem_filter.mp hw).2
        have dg := ordered w (mem_filter.mp hw).1
        have dt' : t w ≠ n := by omega
        have dg' : g w ≠ n := by omega
        simp [monochrome,hw,new,dg',dt']
      · simp [monochrome,hw]
    have split : (monochrome old g t new).card + (monochrome fresh g t new).card =
        (monochrome wins g t new).card := by
      unfold monochrome old fresh
      simp only [filter_filter]
      simpa only [filter_filter,and_comm] using
        (card_filter_add_card_filter_not (s := wins.filter (fun w => new (g w) = new (t w)))
          (p := fun w => t w < n))
    have price : q * (monochrome fresh g t new).card ≤ fresh.card := by
      rw [hf]
      exact (Nat.mul_le_mul_left q (Nat.le_of_lt_succ hc)).trans
        (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self fresh.card q)
    refine ⟨new,?_⟩
    rw [←split, Nat.mul_add, ho, ←hsum]
    exact Nat.add_le_add small price

theorem few_monochrome {W : Type*} (wins : Finset W) (g t : W → Nat)
    (ordered : ∀ w ∈ wins, g w < t w) (q : Nat) (hq : 0 < q) :
    ∃ color : Nat → Fin q, q * (monochrome wins g t color).card ≤ wins.card := by
  apply color_below g t q hq (wins.sup t + 1) wins _ ordered
  intro w hw
  exact Nat.lt_succ_of_le (le_sup hw)

end SplayLossSample
