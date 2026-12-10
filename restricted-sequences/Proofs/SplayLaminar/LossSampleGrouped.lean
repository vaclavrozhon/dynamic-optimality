import SplayLaminar.LossSample
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Basic

/-! Independent rectangles share one witness budget. Encode the finitely many
group names without changing the relative order inside any row or column. -/
namespace SplayLossSample
open Finset

theorem grouped {S W G : Type*} [DecidableEq G]
    (sites : Finset S) (wins : Finset W) (grp : S → G) (row col : S → Nat)
    (wgrp : W → G) (fromRow toRow toCol : W → Nat)
    (inj : Set.InjOn (fun x => (grp x,row x,col x)) (↑sites : Set S))
    (bracket : ∀ i ∈ sites, ∀ j ∈ sites, ∀ k ∈ sites, ∀ v ∈ sites,
      grp i = grp j → grp k = grp j → grp v = grp j →
      row i = row j → row k = row j → col j = col v →
      row j < row v → col i < col j → col j < col k →
      ∃ w ∈ wins, wgrp w = grp j ∧ fromRow w = row j ∧ toRow w = row v ∧ toCol w = col v)
    (q : Nat) (hq : 0 < q) :
    q*sites.card ≤ 2*q*(sites.image (fun s => (grp s,row s))).card +
      q*q*(sites.image (fun s => (grp s,col s))).card + wins.card := by
  classical
  let groups := (sites.image grp).toList
  let pack (g : G) (i : Nat) := Nat.pair (groups.idxOf g) i
  have unpair {s t : S} (sok : s ∈ sites) {i j : Nat}
      (h : pack (grp s) i = pack (grp t) j) : grp s = grp t ∧ i = j := by
    obtain ⟨e,f⟩ := Nat.pair_eq_pair.mp h
    exact ⟨(List.idxOf_inj (by simpa [groups] using mem_image_of_mem grp sok)).mp e,f⟩
  have order {g : G} {i j : Nat} (h : pack g i < pack g j) : i < j :=
    (show StrictMono (pack g) from fun _ _ lt => Nat.pair_lt_pair_right _ lt).lt_iff_lt.mp h
  let embed (s : S) := (pack (grp s) (row s),pack (grp s) (col s))
  let cells := sites.image embed
  have size : cells.card = sites.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    have rr := unpair ha (congrArg Prod.fst eq)
    have cc := unpair ha (congrArg Prod.snd eq)
    exact inj ha hb (Prod.ext rr.1 (Prod.ext rr.2 cc.2))
  have palette (f : S → Nat) :
      (sites.image (fun s => pack (grp s) (f s))).card ≤
        (sites.image (fun s => (grp s,f s))).card := by
    let names := sites.image (fun s => (grp s,f s))
    have combine : names.image (fun p => pack p.1 p.2) =
        sites.image (fun s => pack (grp s) (f s)) := by rw [show names = _ from rfl, image_image]; rfl
    rw [←combine]; exact card_image_le
  have br : ∀ {a b c l r : Nat}, (a,l) ∈ cells → (a,c) ∈ cells →
      (a,r) ∈ cells → (b,c) ∈ cells → a < b → l < c → c < r →
      ∃ w ∈ wins, pack (wgrp w) (fromRow w) = a ∧
        pack (wgrp w) (toRow w) = b ∧ pack (wgrp w) (toCol w) = c := by
    intro a b c l r hil hjc hkr hvc ab lc cr
    obtain ⟨i,hi,ei⟩ := mem_image.mp hil
    obtain ⟨j,hj,ej⟩ := mem_image.mp hjc
    obtain ⟨k,hk,ek⟩ := mem_image.mp hkr
    obtain ⟨v,hv,ev⟩ := mem_image.mp hvc
    change (pack (grp i) (row i),pack (grp i) (col i)) = (a,l) at ei
    change (pack (grp j) (row j),pack (grp j) (col j)) = (a,c) at ej
    change (pack (grp k) (row k),pack (grp k) (col k)) = (a,r) at ek
    change (pack (grp v) (row v),pack (grp v) (col v)) = (b,c) at ev
    obtain ⟨ir,ic⟩ := Prod.mk.inj ei
    obtain ⟨jr,jc⟩ := Prod.mk.inj ej
    obtain ⟨kr,kc⟩ := Prod.mk.inj ek
    obtain ⟨vr,vc⟩ := Prod.mk.inj ev
    obtain ⟨ig,ij⟩ := unpair hi (ir.trans jr.symm)
    obtain ⟨kg,kj⟩ := unpair hk (kr.trans jr.symm)
    obtain ⟨vg,vj⟩ := unpair hv (vc.trans jc.symm)
    rw [vg] at vr vc
    rw [ig] at ic
    rw [kg] at kc
    obtain ⟨w,hw,wg,wf,wt,wc⟩ := bracket i hi j hj k hk v hv ig kg vg ij kj vj.symm
      (order (jr ▸ vr ▸ ab)) (order (ic ▸ jc ▸ lc)) (order (jc ▸ kc ▸ cr))
    exact ⟨w,hw,by simpa only [wg,wf] using jr,by simpa only [wg,wt] using vr,
      by simpa only [wg,wc] using vc⟩
  have estimate := fixed_region_any cells wins _ _ _ br q hq
  rw [size] at estimate
  simp only [cells,image_image,embed] at estimate
  exact estimate.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (palette row)) (Nat.mul_le_mul_left _ (palette col))) _)

end SplayLossSample
