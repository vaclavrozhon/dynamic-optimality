module
public import SplayLaminar.StageCounts
public import SplayLaminar.Windows
public import SplayLaminar.Tariff
import Mathlib.Tactic

/-! Exact finite invoices for the two fringe passes. A receipt may carry
an arbitrary nonnegative physical weight, so the same identity applies
to visits and to historical-frame occurrences attached to a visit. -/
@[expose] public section
namespace SplayLaminar
open Finset
noncomputable section

namespace Mesh
variable {g : Nat} (M : Mesh g)

def destinations (F : Band) (k : Nat) : Finset Band :=
  ((range g).filter (fun x=>M.Piece F k (M.cell k x) x)).image (M.cell k)

def pieceArity (F : Band) : Nat := ∑k∈range M.depth,(M.destinations F k).card

theorem hull_arity (A : Finset Band) (valid : ∀F∈A,F.Valid g) (lam : Laminar A) :
    ∑F∈A,M.pieceArity F ≤ 4*g*M.depth := by
  have family := laminar_card A g valid lam
  calc
    _ ≤ ∑F∈A,(2*M.depth) := sum_le_sum (fun F _=>by
      calc
        _ ≤ ∑_k∈range M.depth,2 := sum_le_sum (fun k _=>M.positive_parents k)
        _ = _ := by simp [Nat.mul_comm])
    _ = A.card*(2*M.depth) := by simp
    _ ≤ _ := by
      have cnt : A.card≤2*g := by omega
      have bill := Nat.mul_le_mul_right (2*M.depth) cnt
      nlinarith

/-- Every ever-dispatched child has its full fine-label arity charged
at most once per stage, including across different original hulls. -/
theorem expansion_arity : (∑k∈range M.depth, ∑B∈M.blocks (k+1), (B.hi-B.lo)) = g*M.depth := by
  simp [M.fine_arity,Nat.mul_comm]

def locations : Finset (Nat×Band) :=
  (range M.depth).biUnion (fun k=>(M.blocks k).image (fun P=>(k,P)))

theorem mem_locations {k : Nat} {P : Band} :
    (k,P)∈M.locations ↔ k<M.depth ∧ P∈M.blocks k := by
  simp [locations]

def place (F : Band) (x : Nat) : Nat×Band :=
  if h : F.Has x ∧ x<g then
    let k := Classical.choose (M.piece_exists h.1 h.2)
    (k,M.cell k x)
  else (0,⟨0,0⟩)

theorem place_spec {F : Band} {x : Nat} (inF : F.Has x) (live : x<g) :
    M.Piece F (M.place F x).1 (M.place F x).2 x := by
  have yes : F.Has x ∧ x<g := ⟨inF,live⟩
  simp only [place,dif_pos yes]
  obtain ⟨P,hP⟩ := Classical.choose_spec (M.piece_exists inF live)
  rwa [hP.2.2.1]

theorem place_in {F : Band} {x : Nat} (inF : F.Has x) (live : x<g) :
    M.place F x∈M.locations := by
  have h := M.place_spec inF live
  have yes : (M.place F x).2∈M.blocks (M.place F x).1 :=
    mem_image.2 ⟨x,mem_range.2 live,h.2.2.1⟩
  exact (M.mem_locations).2 ⟨h.2.1,yes⟩

theorem place_iff {F P : Band} {x k : Nat} (inF : F.Has x) (live : x<g) :
    M.place F x=(k,P) ↔ M.Piece F k P x := by
  constructor
  · intro e;have h := M.place_spec inF live;rwa [e] at h
  · intro h
    have u := M.piece_unique (M.place_spec inF live) h
    exact Prod.ext u.1 u.2

theorem conserve {σ : Type*} [DecidableEq σ] (S : Finset σ) (owner : σ→Band) (key : σ→Nat)
    (weight : σ→Nat) (fits : ∀z∈S,(owner z).Has (key z) ∧ key z<g) :
    (∑u∈M.locations, ∑z∈S.filter (fun z=>M.Piece (owner z) u.1 u.2 (key z)),weight z) =
    ∑z∈S,weight z := by
  have eq := Finset.sum_fiberwise_of_maps_to (s:=S) (t:=M.locations)
    (g:=fun z=>M.place (owner z) (key z))
    (fun z zm=> M.place_in (fits z zm).1 (fits z zm).2) weight
  apply Eq.trans _ eq
  apply sum_congr rfl
  rintro ⟨k,P⟩ _
  apply sum_congr _ (fun _ _=>rfl)
  apply filter_congr
  intro z zm
  exact (M.place_iff (fits z zm).1 (fits z zm).2).symm

end Mesh

/-- Sum the genuine single-interval estimates for a direct family or
a child-expansion family. The right side needs only their summed budgets. -/
theorem sum_fringe {σ : Type*} [DecidableEq σ] (S : Finset σ) (b e : Nat)
    (q p v h out : σ→Nat) (Q P V H : Nat)
    (one : ∀z∈S,Fringe b e (q z) (p z) (v z) (h z) (out z))
    (qs : ∑z∈S,q z≤Q) (ps : ∑z∈S,p z≤P) (vs : ∑z∈S,v z≤V) (hs : ∑z∈S,h z≤H) :
    Fringe b e Q P V H (∑z∈S,out z) := by
  have sum := sum_le_sum one
  unfold Fringe at *
  push_cast at sum ⊢
  simp only [sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum] at sum
  have q' : ∑z∈S,(q z:ℚ)≤Q := by exact_mod_cast qs
  have p' : ∑z∈S,(p z:ℚ)≤P := by exact_mod_cast ps
  have v' : ∑z∈S,(v z:ℚ)≤V := by exact_mod_cast vs
  have h' : ∑z∈S,(h z:ℚ)≤H := by exact_mod_cast hs
  exact sum.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add q' p') (by positivity))
    (mul_le_mul_of_nonneg_left v' (by positivity)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by positivity)) (by positivity)))

#print axioms Mesh.hull_arity
#print axioms Mesh.conserve
#print axioms sum_fringe
end
end SplayLaminar
