import Splay.CaptureSeal

/-! Synthetic receipts record persistent true children immediately after the
actual donor death. The lag exclusion distinguishes equality at a donor pop. -/
namespace DequeSplay
open Forest
namespace Trace

/-- An observed actual capture, with the same true tag at acquisition and
at the post-removal near spine. -/
structure Receipt (H : Trace) where
  donor : Nat
  target : Nat
  acquire : Nat
  date : Nat
  valid : donor<H.n
  before : acquire<donor
  pair : H.Capture acquire donor target
  tagOnCapture : H.Tag acquire target date
  released : target∈(H.atTime (donor+1)).roots
  tagOnRelease : H.Tag (donor+1) target date

theorem Receipt.target_after {H : Trace} (z : H.Receipt) : z.donor<z.target :=
  (H.capture_path z.pair).interior (H.ordered _ (by have := z.before; have := z.valid; omega)) |>.2.2.1

theorem Receipt.far {H : Trace} (z : H.Receipt) : (H.op z.date).Far z.target := by
  obtain ⟨pr,xr,lt,_⟩ := (H.capture_path z.pair).interior
    (H.ordered z.acquire (by have := z.before; have := z.valid; omega))
  obtain ⟨a,tag⟩ := H.tag_exists (by have := z.before; have := z.valid; omega) (root_mem pr)
  exact (H.increasing_tags (by have := z.before; have := z.valid; omega)
    lt pr xr tag z.tagOnCapture).2

/-- A later event on y before an unchanged root x is seen forces x<y
whenever y is still alive at that later visit. -/
theorem below_later_tag (H : Trace) {t x f y g} (valid : t≤H.n)
    (tag : H.Tag t x f) (fg : f<g) (gt : g<t) (ey : (H.op g).Root y)
    (early : t≤y) (visible : x∈(H.atTime t).roots) : x<y := by
  rcases Nat.lt_trichotomy x y with h|eq|yx
  · exact h
  · subst y; exact (tag.2.2 g fg gt ey).elim
  · have gy := (H.step g (by omega)).root_after ey
    obtain ⟨u,lo,hi,far⟩ := H.global_witness (by omega : g+1≤t) valid gy early yx visible
    exact (tag.2.2 u (by omega) hi (.inr far)).elim

/-- Every exception to the cross-row order rule must straddle the earlier
donor death: the new target tag is earlier and its acquisition strictly later.
In particular acquisition on the earlier donor's own pop is impossible. -/
theorem receipt_straddles {H : Trace} (x y : H.Receipt)
    (later : x.donor<y.donor) (order : x.date<y.date) (old : y.date<x.donor)
    (notDead : y.donor<x.target) : x.donor<y.acquire := by
  have valid := x.valid
  have targetAfter := y.target_after
  have xy := H.below_later_tag (by omega) x.tagOnRelease order (by omega)
    y.tagOnCapture.2.1 (by omega) x.released
  apply Nat.lt_of_not_ge
  intro bad
  exact H.capture_seals y.pair (by omega : y.acquire≤x.donor+1)
    (by omega) (by omega) notDead xy x.released

/-- At most k marks in an acquisition-ordered retained row can all straddle
one cut. Lag is counted in the same real donor row, among all named captures. -/
theorem straddle_bound {α : Type} (row : List α) (v f : α→Nat) (s k : Nat)
    (order : row.Pairwise (fun a b=>v a<v b))
    (straddle : ∀a∈row, f a<s ∧ s<v a)
    (lag : ∀a∈row, (row.filter (fun b=>decide (f a<v b ∧ v b<v a))).length<k) :
    row.length≤k := by
  cases row with
  | nil => simp
  | cons a rest =>
    let all := a::rest
    have nonempty : all≠[] := by simp [all]
    let z := all.getLast nonempty
    have zmem : z∈all := List.getLast_mem nonempty
    have lastSplit : all.dropLast++[z]=all := List.dropLast_concat_getLast nonempty
    have same : (all.filter (fun b=>decide (f z<v b ∧ v b<v z)))=all.dropLast := by
      have l : ∀b∈all.dropLast, f z<v b ∧ v b<v z := by
        intro b mb
        have whole : b∈all := by rw [←lastSplit]; simp [mb]
        have ord : (all.dropLast++[z]).Pairwise (fun a b=>v a<v b) := by rw [lastSplit]; exact order
        have smaller := (List.pairwise_append.mp ord).2.2
        exact ⟨Nat.lt_trans (straddle z zmem).1 (straddle b whole).2,smaller b mb z (by simp)⟩
      have exactLeft : all.dropLast.filter (fun b=>decide (f z<v b ∧ v b<v z))=all.dropLast :=
        List.filter_eq_self.mpr (by intro b mb; simpa using l b mb)
      calc
        _ = (all.dropLast++[z]).filter (fun b=>decide (f z<v b ∧ v b<v z)) :=
          congrArg (List.filter _) lastSplit.symm
        _ = all.dropLast := by rw [List.filter_append,exactLeft]; simp
    have bound := lag z zmem
    change (all.filter _).length<k at bound
    rw [same] at bound
    have sz := congrArg List.length lastSplit
    simp only [List.length_append,List.length_singleton] at sz
    change all.length≤k
    omega

end Trace
end DequeSplay

