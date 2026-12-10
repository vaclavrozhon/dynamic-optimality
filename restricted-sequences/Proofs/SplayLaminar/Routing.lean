module
public import SplayLaminar.Intervals
import Mathlib.Tactic

/-! Geometry of refining a shrinking occupied interval on a nested linear
partition. All integers label actual fine cells. Positivity and physical
visits may be supplied by any time-indexed evolution. -/
@[expose] public section
namespace SplayLaminar
open Finset
noncomputable section

/-- Cell containing a fine label at each level. Level zero is treated as
the parent of all first-stage pieces, including a full-universe piece. -/
structure Mesh (g : Nat) where
  depth : Nat
  pos : 0<depth
  cell : Nat → Nat → Band
  valid : ∀k x, x<g → (cell k x).Valid g
  inside : ∀k x, x<g → (cell k x).Has x
  const : ∀k x y, x<g → (cell k x).Has y → cell k y=cell k x
  root : ∀x, x<g → cell 0 x=⟨0,g⟩
  nested : ∀k x, x<g → (cell (k+1) x).Within (cell k x)
  last : ∀x, x<g → cell depth x=⟨x,x+1⟩

namespace Mesh
variable {g : Nat} (M : Mesh g)

theorem descendant {a b x : Nat} (ab : a≤b) (live : x<g) :
    (M.cell b x).Within (M.cell a x) := by
  induction b,ab using Nat.le_induction with
  | base => exact ⟨le_refl _,le_refl _⟩
  | succ b _ ih => exact Band.within_trans (M.nested b x live) ih

def Piece (F : Band) (k : Nat) (P : Band) (x : Nat) : Prop :=
  x<g ∧ k<M.depth ∧ M.cell k x=P ∧ (M.cell (k+1) x).Within F ∧ (k=0 ∨ ¬P.Within F)

instance (F : Band) (k : Nat) (P : Band) (x : Nat) : Decidable (M.Piece F k P x) := by
  unfold Piece; infer_instance

def pieces (F : Band) (k : Nat) (P : Band) : Finset Nat :=
  (range g).filter (M.Piece F k P)

theorem piece_has {F P : Band} {k x : Nat} (px : M.Piece F k P x) : F.Has x :=
  Band.has_of_within (M.inside _ _ px.1) px.2.2.2.1

theorem piece_parent_has {F P : Band} {k x : Nat} (px : M.Piece F k P x) : P.Has x := by
  rw [←px.2.2.1]
  exact M.inside _ _ px.1

theorem between_cells {F : Band} {k x y z : Nat} (live : z<g)
    (xy : x≤y) (yz : y≤z) (fx : (M.cell k x).Within F) (fz : (M.cell k z).Within F) :
    (M.cell k y).Within F := by
  have lx : x<g := by omega
  have ly : y<g := by omega
  obtain ⟨yl,yr⟩ := M.inside k y ly
  obtain ⟨xl,xr⟩ := M.inside k x lx
  obtain ⟨zl,zr⟩ := M.inside k z live
  have xlow := fx.1
  have zhigh := fz.2
  constructor
  · by_contra! bad
    have contains : (M.cell k y).Has x := ⟨by omega,by omega⟩
    rw [M.const k y x ly contains] at fx
    exact (Nat.not_lt_of_ge fx.1) bad
  · by_contra! bad
    have contains : (M.cell k y).Has z := ⟨by omega,by omega⟩
    rw [M.const k y z ly contains] at fz
    exact (Nat.not_lt_of_ge fz.2) bad

theorem piece_convex {F P : Band} {k x y z : Nat} (xy : x≤y) (yz : y≤z)
    (px : M.Piece F k P x) (pz : M.Piece F k P z) : M.Piece F k P y := by
  obtain ⟨xg,dk,xp,xf,ok⟩ := px
  obtain ⟨zg,_,zp,zf,_⟩ := pz
  have yp : M.cell k y=P := by
    have a := M.inside k x xg
    have b := M.inside k z zg
    rw [xp] at a
    rw [zp] at b
    have c : P.Has y := ⟨a.1.trans xy,yz.trans_lt b.2⟩
    rw [←xp] at c ⊢
    exact M.const k x y xg c
  exact ⟨by omega,dk,yp,M.between_cells zg xy yz xf zf,ok⟩

theorem piece_unique {F P Q : Band} {a b x : Nat}
    (px : M.Piece F a P x) (qx : M.Piece F b Q x) : a=b ∧ P=Q := by
  have no_lt {k l : Nat} {U V : Band} (p : M.Piece F k U x) (q : M.Piece F l V x)
      (kl : k<l) : False := by
    have down := M.descendant (x:=x) (show k+1≤l by omega) p.1
    have into := Band.within_trans down p.2.2.2.1
    rw [q.2.2.1] at into
    rcases q.2.2.2.2 with lo|no
    · omega
    · exact no into
  have eq : a=b := by
    exact Nat.le_antisymm (Nat.le_of_not_gt (no_lt qx px)) (Nat.le_of_not_gt (no_lt px qx))
  subst b
  exact ⟨rfl,px.2.2.1.symm.trans qx.2.2.1⟩

theorem piece_exists {F : Band} {x : Nat} (here : F.Has x) (live : x<g) :
    ∃k P,M.Piece F k P x := by
  have supply : ∃t, 1≤t ∧ t≤M.depth ∧ (M.cell t x).Within F := by
    refine ⟨M.depth,M.pos,le_refl _,?_⟩
    rw [M.last x live]
    exact ⟨here.1,here.2⟩
  let t := Nat.find supply
  obtain ⟨p,td,fit⟩ := Nat.find_spec supply
  change 1≤t at p
  change t≤M.depth at td
  change (M.cell t x).Within F at fit
  have eq : t-1+1=t := by omega
  refine ⟨t-1,M.cell (t-1) x,live,by omega,rfl,by rwa [eq],?_⟩
  by_cases z : t-1=0
  · exact Or.inl z
  · right
    intro smaller
    have contra : t≤t-1 := Nat.find_min' supply ⟨by omega,by omega,smaller⟩
    omega

/-- The two boundary parents are the only possible nonroot destinations
of a single occupied interval at one level. -/
theorem boundary_parent {F P : Band} {k x : Nat} (positive : 0<k)
    (px : M.Piece F k P x) : P=M.cell k F.lo ∨ P=M.cell k (F.hi-1) := by
  have inside := M.piece_has px
  have own := M.piece_parent_has px
  have not := px.2.2.2.2.resolve_left (by omega)
  have protrudes : P.lo<F.lo ∨ F.hi<P.hi := by
    unfold Band.Within at not
    omega
  rcases protrudes with left|right
  · left
    have mem : P.Has F.lo := ⟨left.le,inside.1.trans_lt own.2⟩
    rw [←px.2.2.1] at mem ⊢
    exact (M.const k x _ px.1 mem).symm
  · right
    have mem : P.Has (F.hi-1) := ⟨by have := own.1;have := inside.2; omega,by omega⟩
    rw [←px.2.2.1] at mem ⊢
    exact (M.const k x _ px.1 mem).symm

/-- On an intermediate physically occupied date, the later piece is
retained in full. Even distinct original unions can induce equal pieces. -/
theorem piece_between {small middle large P : Band} {k x : Nat}
    (sl : small.Within middle) (lg : middle.Within large)
    (left : M.Piece small k P x) (support : k=0 ∨ ¬P.Within large) :
    M.Piece middle k P x := by
  refine ⟨left.1,left.2.1,left.2.2.1,Band.within_trans left.2.2.2.1 sl,?_⟩
  exact support.imp_right (fun no pp => no (Band.within_trans pp lg))

theorem positive_parents {F : Band} (k : Nat) :
    ((range g).filter (fun x=> M.Piece F k (M.cell k x) x) |>.image (M.cell k)).card≤2 := by
  let A := (range g).filter (fun x=>M.Piece F k (M.cell k x) x)
  by_cases k0 : k=0
  · subst k
    have sub : A.image (M.cell 0) ⊆ {⟨0,g⟩} := by
      intro p h
      obtain ⟨x,m,rfl⟩ := mem_image.1 h
      exact mem_singleton.2 (M.root x (mem_range.1 (mem_filter.1 m).1))
    have u := card_le_card sub
    simp only [card_singleton] at u
    exact u.trans (by decide)
  · have sub : A.image (M.cell k) ⊆ {M.cell k F.lo,M.cell k (F.hi-1)} := by
      intro p h
      obtain ⟨x,m,rfl⟩ := mem_image.1 h
      have p := M.boundary_parent (by omega : 0<k) (mem_filter.1 m).2
      simpa using p
    exact (card_le_card sub).trans (card_le_two)

#print axioms piece_exists
#print axioms piece_between
#print axioms positive_parents
end Mesh
end
end SplayLaminar
