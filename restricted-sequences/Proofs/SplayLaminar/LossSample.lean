import SplayLaminar.LossSampleColor

/-! Sampling a fixed rectangle of ordered rows and columns. Every witness
has fixed source and destination rows and a fixed destination column.
A bracketed earlier row supplies a witness for the later site. -/

namespace SplayLossSample
open Finset

private noncomputable def lowest (A : Finset Nat) : Nat :=
  if h : A.Nonempty then A.min' h else 0

private theorem lowest_mem (A : Finset Nat) (h : A.Nonempty) : lowest A ∈ A := by
  simpa only [lowest,dite_eq_left h] using A.min'_mem h

private theorem lowest_le (A : Finset Nat) {x : Nat} (h : x ∈ A) : lowest A ≤ x := by
  have ne : A.Nonempty := ⟨x,h⟩
  simpa [lowest,ne] using A.min'_le x h

private theorem fixed_color {W : Type*} (cells : Finset (Nat × Nat)) (wins : Finset W)
    (fromRow toRow toCol : W → Nat)
    (bracket : ∀ {a b c l r : Nat}, (a,l) ∈ cells → (a,c) ∈ cells → (a,r) ∈ cells →
      (b,c) ∈ cells → a < b → l < c → c < r →
      ∃ w ∈ wins, fromRow w = a ∧ toRow w = b ∧ toCol w = c)
    {q : Nat} (color : Nat → Fin q) :
    cells.card ≤ 2 * (cells.image Prod.fst).card + q * (cells.image Prod.snd).card +
      (monochrome wins fromRow toRow color).card := by
  classical
  let rows := cells.image Prod.fst
  let cols := cells.image Prod.snd
  let fiber := fun a : Nat => (cells.filter (fun e => e.1 = a)).image Prod.snd
  have inFiber {a c : Nat} : c ∈ fiber a ↔ (a,c) ∈ cells := by
    constructor
    · rintro h
      obtain ⟨⟨i,j⟩,hi,hj⟩ := mem_image.mp h
      obtain ⟨hm,he⟩ := mem_filter.mp hi
      change i = a at he
      change j = c at hj
      simpa [he,hj] using hm
    · intro h
      exact mem_image.mpr ⟨(a,c),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  let lo := fun a => lowest (fiber a)
  let hi := fun a => (fiber a).sup id
  let good := cells.filter (fun e => lo e.1 < e.2 ∧ e.2 < hi e.1)
  let candidates := fun (k : Fin q) (c : Nat) =>
    (good.filter (fun e => color e.1 = k ∧ e.2 = c)).image Prod.fst
  let keys := (univ : Finset (Fin q)) ×ˢ cols
  let ports := keys.image (fun v => (lowest (candidates v.1 v.2),v.2))
  let left := rows.image (fun a => (a,lo a))
  let right := rows.image (fun a => (a,hi a))
  let bill := (monochrome wins fromRow toRow color).image (fun w => (toRow w,toCol w))
  have cover : cells ⊆ ((left ∪ right) ∪ ports) ∪ bill := by
    rintro ⟨b,c⟩ hb
    have rf : b ∈ rows := mem_image.mpr ⟨(b,c),hb,rfl⟩
    have cf : c ∈ cols := mem_image.mpr ⟨(b,c),hb,rfl⟩
    have base := inFiber.mpr hb
    have lc : lo b ≤ c := lowest_le _ base
    have ch : c ≤ hi b := le_sup (f := id) base
    by_cases bl : lo b = c
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨b,rf,by simp [bl]⟩)))
    by_cases br : hi b = c
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨b,rf,by simp [br]⟩)))
    have bg : (b,c) ∈ good := mem_filter.mpr ⟨hb,by change lo b < c ∧ c < hi b; omega⟩
    let K := candidates (color b) c
    have bk : b ∈ K := mem_image.mpr ⟨(b,c),mem_filter.mpr ⟨bg,rfl,rfl⟩,rfl⟩
    let a := lowest K
    have ab : a ≤ b := lowest_le _ bk
    by_cases eq : a = b
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(color b,c),mem_product.mpr ⟨mem_univ _,cf⟩,Prod.ext eq rfl⟩))
    have ak : a ∈ K := lowest_mem _ ⟨_,bk⟩
    obtain ⟨⟨u,v⟩,huv,ua⟩ := mem_image.mp ak
    change u = a at ua
    obtain ⟨hg,cc,vc⟩ := mem_filter.mp huv
    change v = c at vc
    subst u
    subst v
    obtain ⟨hac,hal,har⟩ := mem_filter.mp hg
    change lo a < c at hal
    change c < hi a at har
    have nea : (fiber a).Nonempty := ⟨_,inFiber.mpr hac⟩
    have min_mem : lo a ∈ fiber a := lowest_mem _ nea
    have max_mem : hi a ∈ fiber a := by
      dsimp only [hi]
      rw [← Finset.sup'_eq_sup nea, ← Finset.max'_eq_sup']
      exact Finset.max'_mem _ _
    obtain ⟨w,hw,fw,tw,cw⟩ := bracket (inFiber.mp min_mem) hac (inFiber.mp max_mem) hb
      (lt_of_le_of_ne ab eq) hal har
    exact mem_union_right _ (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,by simpa [fw,tw] using cc⟩,
      Prod.ext tw cw⟩)
  have boundary : (left ∪ right).card ≤ rows.card + rows.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have portBound : ports.card ≤ q * cols.card := by
    have h : ports.card ≤ keys.card := card_image_le
    simpa [keys] using h
  have billBound : bill.card ≤ (monochrome wins fromRow toRow color).card := card_image_le
  have count := (card_le_card cover).trans (card_union_le _ _)
  have count' := card_union_le (left ∪ right) ports
  change cells.card ≤ 2*rows.card + q*cols.card + _
  omega

theorem fixed_region {W : Type*} (cells : Finset (Nat × Nat)) (wins : Finset W)
    (fromRow toRow toCol : W → Nat) (ordered : ∀ w ∈ wins, fromRow w < toRow w)
    (bracket : ∀ {a b c l r : Nat}, (a,l) ∈ cells → (a,c) ∈ cells → (a,r) ∈ cells →
      (b,c) ∈ cells → a < b → l < c → c < r →
      ∃ w ∈ wins, fromRow w = a ∧ toRow w = b ∧ toCol w = c)
    (q : Nat) (hq : 0 < q) :
    q*cells.card ≤ 2*q*(cells.image Prod.fst).card + q*q*(cells.image Prod.snd).card + wins.card := by
  obtain ⟨color,small⟩ := few_monochrome wins fromRow toRow ordered q hq
  have estimate := Nat.mul_le_mul_left q (fixed_color cells wins fromRow toRow toCol bracket color)
  rw [Nat.mul_add,Nat.mul_add] at estimate
  calc
    _ ≤ _ := estimate
    _ ≤ _ := by
      rw [← Nat.mul_assoc, Nat.mul_comm q 2, ← Nat.mul_assoc]
      exact Nat.add_le_add_left small _

/-- A larger billing pool may use arbitrary row labels on unused witnesses. -/
theorem fixed_region_any {W : Type*} (cells : Finset (Nat × Nat)) (wins : Finset W)
    (fromRow toRow toCol : W → Nat)
    (bracket : ∀ {a b c l r : Nat}, (a,l) ∈ cells → (a,c) ∈ cells → (a,r) ∈ cells →
      (b,c) ∈ cells → a < b → l < c → c < r →
      ∃ w ∈ wins, fromRow w = a ∧ toRow w = b ∧ toCol w = c)
    (q : Nat) (hq : 0 < q) :
    q*cells.card ≤ 2*q*(cells.image Prod.fst).card + q*q*(cells.image Prod.snd).card + wins.card := by
  classical
  let active := wins.filter (fun w => fromRow w < toRow w)
  have estimate := fixed_region cells active fromRow toRow toCol
    (fun _ hw => (mem_filter.mp hw).2) (by
      intro a b c l r hal hac har hbc ab lc cr
      obtain ⟨w,hw,fw,tw,cw⟩ := bracket hal hac har hbc ab lc cr
      exact ⟨w,mem_filter.mpr ⟨hw,by simpa [fw,tw] using ab⟩,fw,tw,cw⟩) q hq
  exact estimate.trans (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)

end SplayLossSample
