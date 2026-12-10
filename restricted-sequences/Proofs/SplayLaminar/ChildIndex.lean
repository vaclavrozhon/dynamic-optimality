module
public import SplayLaminar.StageCounts
import Mathlib.Tactic

/-! Consecutive child labels of a geometric parent, reindexed to a
fresh alphabet of its exact arity. Local hull endpoints may coincide
after trimming; membership and all strict endpoint tests remain exact. -/
@[expose] public section
namespace SplayLaminar.Mesh
open Finset
noncomputable section
variable {g : Nat} (M : Mesh g)

theorem same_left {k : Nat} {B C : Band} (bm : B∈M.blocks k) (cm : C∈M.blocks k)
    (eq : B.lo=C.lo) : B=C :=
  (M.cell_at_lo bm).symm.trans ((congrArg (M.cell k) eq).trans (M.cell_at_lo cm))

theorem sorted_blocks {k : Nat} {B C : Band} (bm : B∈M.blocks k) (cm : C∈M.blocks k)
    (before : B.lo<C.lo) : B.hi≤C.lo := by
  by_contra! no
  obtain ⟨x,xm,cx⟩ := mem_image.1 bm
  have hit : (M.cell k x).Has C.lo := cx ▸ (show B.Has C.lo from ⟨before.le,no⟩)
  have B_eq_C := ((M.const k x C.lo (mem_range.1 xm) hit).trans cx).symm.trans (M.cell_at_lo cm)
  exact (Nat.ne_of_lt before) (congrArg Band.lo B_eq_C)

def index (k : Nat) (P B : Band) : Nat :=
  ((M.children k P).filter (fun C=>C.lo<B.lo)).card

def localBand (k : Nat) (P F : Band) : Band :=
  ⟨((M.children k P).filter (fun C=>C.lo<F.lo)).card,
   ((M.children k P).filter (fun C=>C.hi≤F.hi)).card⟩

private theorem strict_filter {σ : Type*} [DecidableEq σ] {S : Finset σ} {p q : σ→Prop}
    [DecidablePred p] [DecidablePred q] (sub : ∀x∈S,p x→q x)
    {z : σ} (zm : z∈S) (yes : q z) (no : ¬p z) : (S.filter p).card<(S.filter q).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.2
  constructor
  · intro x mx
    obtain ⟨mem,sat⟩ := mem_filter.1 mx
    exact mem_filter.2 ⟨mem,sub x mem sat⟩
  · intro h
    have inside : z∈S.filter q := mem_filter.2 ⟨zm,yes⟩
    rw [←h] at inside
    exact no (mem_filter.1 inside).2

theorem index_lt {k : Nat} {P B : Band} (mem : B∈M.children k P) :
    M.index k P B < (M.children k P).card := by
  have h := strict_filter (S:=M.children k P) (p:=fun C=>C.lo<B.lo) (q:=fun _=>True)
    (fun _ _ _=>trivial) mem True.intro (lt_irrefl _)
  simpa [index] using h

theorem index_strict {k : Nat} {P B C : Band} (bm : B∈M.children k P)
    (before : B.lo<C.lo) : M.index k P B<M.index k P C :=
  strict_filter (fun _ _ h=>h.trans before) bm before (lt_irrefl _)

theorem index_inj {k : Nat} {P B C : Band} (bm : B∈M.children k P) (cm : C∈M.children k P)
    (eq : M.index k P B=M.index k P C) : B=C := by
  apply M.same_left (mem_filter.1 bm).1 (mem_filter.1 cm).1
  rcases lt_trichotomy B.lo C.lo with h|e|h
  · exact False.elim (Nat.ne_of_lt (M.index_strict bm h) eq)
  · exact e
  · exact False.elim (Nat.ne_of_lt (M.index_strict cm h) eq.symm)

private theorem subfilter {σ : Type*} {A : Finset σ} {p q : σ→Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀x∈A,p x→q x) :
    A.filter p ⊆ A.filter q := by
  intro x xm
  obtain ⟨mem,hit⟩ := mem_filter.1 xm
  exact mem_filter.2 ⟨mem,h x mem hit⟩

theorem index_surj {k i : Nat} {P : Band} (lt : i<(M.children k P).card) :
    ∃B∈M.children k P,M.index k P B=i := by
  let cs := M.children k P
  have sub : cs.image (M.index k P) ⊆ range cs.card := by
    intro a m
    obtain ⟨B,bm,rfl⟩ := mem_image.1 m
    exact mem_range.2 (M.index_lt bm)
  have sz := Finset.card_image_of_injOn (s:=cs) (f:=M.index k P) (fun _ bm _ cm e=>M.index_inj bm cm e)
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa using sz.ge)
  have mem : i∈cs.image (M.index k P) := eq ▸ (mem_range.2 lt)
  exact mem_image.1 mem

theorem local_has {k : Nat} {P B F : Band} (bm : B∈M.children k P) :
    (M.localBand k P F).Has (M.index k P B) ↔ B.Within F := by
  have bvalid := M.block_valid (mem_filter.1 bm).1
  have low : (M.localBand k P F).lo≤M.index k P B ↔ F.lo≤B.lo := by
    constructor
    · intro h
      by_contra! fail
      have counter :=  strict_filter (S:=M.children k P) (p:=fun C=>C.lo<B.lo) (q:=fun C=>C.lo<F.lo)
        (fun _ _ sc=>sc.trans fail) bm fail (lt_irrefl _)
      exact (Nat.not_lt_of_ge h) counter
    · intro h
      exact card_le_card (subfilter (A:=M.children k P) (p:=fun C=>C.lo<F.lo) (q:=fun C=>C.lo<B.lo) (fun C _ ls=>ls.trans_le h))
  have high : M.index k P B < (M.localBand k P F).hi ↔ B.hi≤F.hi := by
    constructor
    · intro h
      by_contra! fail
      have sub : (M.children k P).filter (fun C=>C.hi≤F.hi) ⊆
          (M.children k P).filter (fun C=>C.lo<B.lo) := by
        intro C cm
        obtain ⟨inside,small⟩ := mem_filter.1 cm
        refine mem_filter.2 ⟨inside,?_⟩
        rcases lt_trichotomy C.lo B.lo with low|eq|much
        · exact low
        · have e := M.same_left (mem_filter.1 inside).1 (mem_filter.1 bm).1 eq
          subst C;omega
        · have sorted := M.sorted_blocks (mem_filter.1 bm).1 (mem_filter.1 inside).1 much
          have valid := (M.block_valid (mem_filter.1 inside).1).1
          omega
      exact (Nat.not_lt_of_ge (card_le_card sub)) h
    · intro hf
      apply strict_filter (S:=M.children k P) (p:=fun C=>C.lo<B.lo) (q:=fun C=>C.hi≤F.hi) _ bm hf (lt_irrefl _)
      intro C cm before
      have dis := M.sorted_blocks (mem_filter.1 cm).1 (mem_filter.1 bm).1 before
      exact dis.trans (bvalid.1.le.trans hf)
  exact and_congr low high

theorem local_mono {k : Nat} {P F G : Band} (fg : F.Within G) :
    (M.localBand k P F).Within (M.localBand k P G) :=
  ⟨card_le_card (subfilter (A:=M.children k P) (p:=fun C=>C.lo<G.lo) (q:=fun C=>C.lo<F.lo) (fun _ _ h=>h.trans_le fg.1)),
   card_le_card (subfilter (A:=M.children k P) (p:=fun C=>C.hi≤F.hi) (q:=fun C=>C.hi≤G.hi) (fun _ _ h=>h.trans fg.2))⟩

#print axioms local_has
#print axioms local_mono
end
end SplayLaminar.Mesh
