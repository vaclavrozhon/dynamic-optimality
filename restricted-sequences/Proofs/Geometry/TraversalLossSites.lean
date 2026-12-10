import Geometry.TraversalSwitchDates
import Geometry.TraversalForkRows
import Mathlib.Tactic

/-! The true Greedy split contact calendar. An occurrence is recorded
only in its immediately preceding gap, irrespective of the entering
threshold used on the physical row. -/
namespace DequeTraversal.Trace
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n : Nat} (A : Trace n)

def contactSites : Finset (Σ _ : Nat, Nat) :=
  (range n).sigma fun t => (A.touchedRanks t).toFinset

@[simp] theorem mem_contactSites {t y : Nat} :
    Sigma.mk t y ∈ A.contactSites ↔ A.Hit t y := by
  simp only [contactSites, mem_sigma, mem_range, List.mem_toFinset, touchedRanks_mem]
  exact ⟨And.right, fun h => ⟨A.hit_time h, h⟩⟩

theorem contactSites_card :
    A.contactSites.card = A.degreeOfDates (List.range n) := by
  rw [contactSites, card_sigma, degreeOfDates, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  apply sum_congr rfl
  intro t _
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)

def receipts : Finset (Σ _ : Nat, Nat) :=
  A.contactSites.filter fun x => ∃ a, A.Previous a x.1 x.2

abbrev Receipt := ↥A.receipts

def Receipt.donor {A : Trace n} (s : A.Receipt) : Nat :=
  Classical.choose (mem_filter.mp s.property).2

theorem Receipt.gap {A : Trace n} (s : A.Receipt) :
    A.Previous s.donor s.val.1 s.val.2 :=
  Classical.choose_spec (mem_filter.mp s.property).2

theorem exists_previous_of_earlier {t y h : Nat} (next : A.Hit t y) (old : A.Hit h y)
    (lt : h < t) : ∃ a, A.Previous a t y := by
  let dates := (range t).filter fun i => A.Hit i y
  have hn : dates.Nonempty := ⟨h, mem_filter.mpr ⟨mem_range.mpr lt,old⟩⟩
  have last := mem_filter.mp (dates.max'_mem hn)
  refine ⟨dates.max' hn,last.2,next,mem_range.mp last.1,?_⟩
  intro v after before hit
  exact (dates.le_max' _ (mem_filter.mpr ⟨mem_range.mpr before,hit⟩)).not_gt after

theorem Receipt.same_cut {A : Trace n} {s v : A.Receipt} {cut : Nat}
    (key : s.val.2 = v.val.2) (s₁ : s.donor < cut) (s₂ : cut ≤ s.val.1)
    (v₁ : v.donor < cut) (v₂ : cut ≤ v.val.1) : s = v := by
  have gs := s.gap
  have gv := v.gap
  rw [← key] at gv
  have sd : s.donor = v.donor := by
    rcases lt_trichotomy s.donor v.donor with lt | eq | gt
    · exact (gs.2.2.2 _ lt (by omega) gv.1).elim
    · exact eq
    · exact (gv.2.2.2 _ gt (by omega) gs.1).elim
  have same := A.previous_next_unique gs (sd ▸ gv)
  apply Subtype.ext
  exact Sigma.ext same (by simpa using key)

theorem contact_budget : A.degreeOfDates (List.range n) ≤ n + A.receipts.card := by
  let first := A.contactSites \ A.receipts
  have once : first.card ≤ (range n).card := by
    apply card_le_card_of_injOn (fun s : Σ _ : Nat, Nat => s.2)
    · intro x hx
      exact mem_range.mpr (A.hit_live (A.mem_contactSites.mp (mem_sdiff.mp hx).1)).1
    · intro x hx y hy same
      change x.2 = y.2 at same
      obtain ⟨hx, nx⟩ := mem_sdiff.mp hx
      obtain ⟨hy, ny⟩ := mem_sdiff.mp hy
      have tx := A.mem_contactSites.mp hx
      have ty := A.mem_contactSites.mp hy
      have eq : x.1 = y.1 := by
        rcases lt_trichotomy x.1 y.1 with lt | eq | gt
        · exact (ny <| mem_filter.mpr ⟨hy,A.exists_previous_of_earlier ty (same ▸ tx) lt⟩).elim
        · exact eq
        · exact (nx <| mem_filter.mpr ⟨hx,A.exists_previous_of_earlier tx (same.symm ▸ ty) gt⟩).elim
      exact Sigma.ext eq (by simpa using same)
  have sub : A.receipts ⊆ A.contactSites := filter_subset _ _
  have total := card_sdiff_add_card_eq_card sub
  rw [← A.contactSites_card]
  change first.card + A.receipts.card = A.contactSites.card at total
  rw [← total]
  simpa using Nat.add_le_add_right once A.receipts.card

end
end DequeTraversal.Trace
