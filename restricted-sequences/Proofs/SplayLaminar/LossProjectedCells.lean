import SplayLaminar.LossProjected
import SplayLaminar.PhysicalSites

/-! A single signed matrix at one level shares columns only between rows in
the same virgin region. The two row coordinates are packed without changing
their chronological order inside a region. -/
namespace SplayLaminar.Preorder.Execution.LossLayout
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {H : Execution} (P : LossLayout H)

def strong (j : Nat) := (P.marks j).filter fun x => x.1 ≠ P.parent x.2

abbrev Site (j : Nat) := ↥(P.strong j)

theorem certificate {j : Nat} (x : P.Site j) : Nonempty (P.Crossing x.val.1 x.val.2) := by
  have h := mem_filter.mp x.property
  exact ((P.mem_marks.mp h.1).1.2.2).resolve_left h.2

def witness {j : Nat} (x : P.Site j) := (P.certificate x).some

def side {j : Nat} (x : P.Site j) : Bool :=
  decide (H.word (P.witness x).donor < P.parent x.val.2)

def encode (a u : Nat) := P.parent u * (H.dates+1) + P.cut a

def signedSites (j : Nat) (s : Bool) : Finset (P.Site j) := univ.filter fun x => P.side x = s

def signed (j : Nat) (s : Bool) : Finset (Nat × Nat) :=
  (P.signedSites j s).image fun x => (P.encode x.val.1 x.val.2,x.val.2)

/-- Elementary geometry of the top keys of the original pieces. -/
structure Coordinates : Prop where
  bound : ∀ {a}, a ∈ P.roots → P.cut a < H.dates+1
  inject : Set.InjOn P.cut P.roots
  separate : ∀ {u v y}, u ∈ P.roots → v ∈ P.roots → P.level u = P.level v →
    y ∈ P.inside u → y ∈ P.inside v → u = v

variable {P}
theorem Site.root_mem {j : Nat} (x : P.Site j) :
    x.val.1 ∈ P.roots ∧ x.val.2 ∈ P.roots ∧ P.level x.val.2 = j := by
  have h := P.mem_marks.mp (mem_filter.mp x.property).1
  exact ⟨h.1.1,h.1.2.1,h.2⟩

theorem encode_fiber {j : Nat} (co : P.Coordinates) (x y : P.Site j)
    (same : P.encode x.val.1 x.val.2 = P.encode y.val.1 y.val.2) :
    P.parent x.val.2 = P.parent y.val.2 ∧ x.val.1 = y.val.1 := by
  have b₁ := co.bound x.root_mem.1
  have b₂ := co.bound y.root_mem.1
  have pos : 0 < H.dates+1 := by omega
  have cut := congrArg (· % (H.dates+1)) same
  simp only [encode,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b₁,Nat.mod_eq_of_lt b₂] at cut
  have owner := co.inject x.root_mem.1 y.root_mem.1 cut
  have raw : P.parent x.val.2 * (H.dates+1) = P.parent y.val.2 * (H.dates+1) := by
    change _ * _ + _ = _ * _ + _ at same
    omega
  exact ⟨Nat.eq_of_mul_eq_mul_right pos raw,owner⟩

theorem Site.same_name {j : Nat} (co : P.Coordinates) (x y : P.Site j)
    (eq : (P.witness x).target = (P.witness y).target) : x = y := by
  have rx := x.root_mem
  have ry := y.root_mem
  have col := co.separate rx.2.1 ry.2.1 (rx.2.2.trans ry.2.2.symm)
    (P.witness x).member (eq ▸ (P.witness y).member)
  have eqs := (P.witness x).same_target (P.witness y) eq (congrArg (fun u=>P.cut (P.parent u)) col)
  exact Subtype.ext (Prod.ext eqs.2.2 col)

theorem signed_card {j : Nat} (co : P.Coordinates) (s : Bool) :
    (P.signed j s).card = (P.signedSites j s).card := by
  apply card_image_of_injective
  intro x y eq
  have row := congrArg Prod.fst eq
  have col := congrArg Prod.snd eq
  exact Subtype.ext (Prod.ext (encode_fiber co x y row).2 col)

theorem signs_cover (co : P.Coordinates) (j : Nat) :
    (P.strong j).card ≤ (P.signed j false).card + (P.signed j true).card := by
  rw [signed_card co,signed_card co]
  have sub : (univ : Finset (P.Site j)) ⊆ P.signedSites j false ∪ P.signedSites j true := by
    intro x _
    cases h : P.side x <;> simp [signedSites,h]
  have bound := (card_le_card sub).trans (card_union_le _ _)
  simpa using bound

theorem signed_cols (j : Nat) (s : Bool) :
    ((P.signed j s).image Prod.snd).card ≤ (P.roots.filter (fun u=>P.level u=j)).card := by
  apply card_le_card
  rintro u um
  obtain ⟨z,zm,rfl⟩ := mem_image.mp um
  obtain ⟨x,_,rfl⟩ := mem_image.mp zm
  exact mem_filter.mpr ⟨x.root_mem.2.1,x.root_mem.2.2⟩

def higher (j : Nat) : Finset (Nat × Nat) :=
  ((P.roots.image P.level).filter (j < ·)).biUnion P.marks

theorem signed_rows (nest : P.Nested) (j : Nat) (s : Bool) :
    ((P.signed j s).image Prod.fst).card ≤ (P.higher j).card := by
  let src (w : Nat × Nat) := w.2 * (H.dates+1) + P.cut w.1
  suffices sub : (P.signed j s).image Prod.fst ⊆ (P.higher j).image src from
    (card_le_card sub).trans card_image_le
  intro u um
  obtain ⟨z,zm,rfl⟩ := mem_image.mp um
  obtain ⟨x,_,rfl⟩ := mem_image.mp zm
  have old := mem_filter.mp x.property
  have h := P.mem_marks.mp old.1
  obtain ⟨lift,strict⟩ := promote nest h.1 old.2
  apply mem_image.mpr
  refine ⟨(x.val.1,P.parent x.val.2),?_,rfl⟩
  apply mem_biUnion.mpr
  refine ⟨P.level (P.parent x.val.2),mem_filter.mpr ⟨mem_image_of_mem _ lift.2.1,?_⟩,?_⟩
  · exact lt_of_eq_of_lt h.2.symm strict
  · exact P.mem_marks.mpr ⟨lift,rfl⟩

end
end SplayLaminar.Preorder.Execution.LossLayout
