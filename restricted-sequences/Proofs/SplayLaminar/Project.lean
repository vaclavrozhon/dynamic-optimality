module
public import SplayLaminar.ChildIndex
public import SplayLaminar.Windows
import Mathlib.Tactic

/-! An actual projected time history on the ordered alphabet of the
children of a particular parent. Dates and all intervening physical
queries are retained, even when the projected active family is empty. -/
@[expose] public section
namespace SplayLaminar
open Finset
noncomputable section

namespace Mesh
variable {g : Nat} (M : Mesh g)

theorem as_child {k x : Nat} {P : Band} (live : x<g) (parent : M.cell k x=P) :
    M.cell (k+1) x∈M.children k P := mem_filter.2
  ⟨mem_image.2 ⟨x,mem_range.2 live,rfl⟩,(M.child_parent live).trans parent⟩

theorem child_at_lo {k : Nat} {P B : Band} (mem : B∈M.children k P) :
    M.cell k B.lo=P ∧ M.cell (k+1) B.lo=B :=
  ⟨(mem_filter.1 mem).2,M.cell_at_lo (mem_filter.1 mem).1⟩

def label (k x : Nat) (P : Band) := M.index k P (M.cell (k+1) x)

theorem local_valid {k : Nat} {P F : Band} (pos : (M.pieces F k P).Nonempty) :
    (M.localBand k P F).Valid (M.children k P).card := by
  have high : (M.localBand k P F).hi≤(M.children k P).card := card_filter_le (M.children k P) (fun C=>C.hi≤F.hi)
  obtain ⟨x,xm⟩ := pos
  have px := (mem_filter.1 xm).2
  have child := M.as_child px.1 px.2.2.1
  have has := (M.local_has child).2 px.2.2.2.1
  exact ⟨has.1.trans_lt has.2,high⟩

theorem local_hit {k x : Nat} {P F : Band} (live : x<g) (parent : M.cell k x=P)
    (has : (M.localBand k P F).Has (M.label k x P)) : F.Has x :=
  Band.has_of_within (M.inside (k+1) x live) ((M.local_has (M.as_child live parent)).1 has)

theorem local_joins {k : Nat} {P F G : Band} (pf : (M.pieces F k P).Nonempty)
    (pg : (M.pieces G k P).Nonempty) (overlap : (M.localBand k P F).Joins (M.localBand k P G)) :
    F.Joins G := by
  let I := M.localBand k P F
  let J := M.localBand k P G
  let x := max I.lo J.lo
  have vi := M.local_valid pf
  have vj := M.local_valid pg
  have hh : I.Has x := ⟨le_max_left _ _,max_lt vi.1 overlap.2⟩
  have hj : J.Has x := ⟨le_max_right _ _,max_lt overlap.1 vj.1⟩
  obtain ⟨B,mem,code⟩ := M.index_surj (hh.2.trans_le vi.2)
  have f := (M.local_has mem).1 (code ▸ hh)
  have g' := (M.local_has mem).1 (code ▸ hj)
  have v := M.block_valid (mem_filter.1 mem).1
  have pt : B.Has B.lo := ⟨le_refl _,v.1⟩
  exact Band.joins_of_same (Band.has_of_within pt f) (Band.has_of_within pt g')

end Mesh

namespace Windows
variable {g : Nat} (H : Windows g) (M : Mesh g)

def localActive (k : Nat) (P : Band) (t : Nat) : Finset Band :=
  ((H.active t).filter (fun F=>(M.pieces F k P).Nonempty)).image (M.localBand k P)

theorem pull_active {k t : Nat} {P Y : Band} (mem : Y∈H.localActive M k P t) :
    ∃F∈H.active t,(M.pieces F k P).Nonempty ∧ M.localBand k P F=Y := by
  obtain ⟨F,fm,fy⟩ := mem_image.1 mem
  exact ⟨F,(mem_filter.1 fm).1,(mem_filter.1 fm).2,fy⟩

def project (k : Nat) (P : Band) : Windows (M.children k P).card where
  active := H.localActive M k P
  visited := fun u i=>∃x, x<g ∧ M.cell k x=P ∧ M.label k x P=i ∧ H.visited u x
  query := fun u i=>∃x, x<g ∧ M.cell k x=P ∧ M.label k x P=i ∧ H.query u x
  valid := by
    intro t Y ym
    obtain ⟨F,_,pf,rfl⟩ := H.pull_active M ym
    exact M.local_valid pf
  disjoint := by
    intro t X xm Y ym overlap
    obtain ⟨F,fm,pf,rfl⟩ := H.pull_active M xm
    obtain ⟨G,gm,pg,rfl⟩ := H.pull_active M ym
    exact congrArg (M.localBand k P) (H.disjoint t F fm G gm (M.local_joins pf pg overlap))
  shrinks := by
    intro s t X Y st xm ym overlap
    obtain ⟨F,fm,pf,rfl⟩ := H.pull_active M xm
    obtain ⟨G,gm,pg,rfl⟩ := H.pull_active M ym
    exact M.local_mono (H.shrinks s t F G st fm gm (M.local_joins pf pg overlap))
  between := by
    intro s u t X Y i su ut xm ym overlap inz see
    obtain ⟨F,fm,pf,rfl⟩ := H.pull_active M xm
    obtain ⟨G,gm,pg,rfl⟩ := H.pull_active M ym
    obtain ⟨z,zg,zp,rfl,seen⟩ := see
    obtain ⟨B,bm,gb,bf⟩ := H.between s u t F G z su ut fm gm (M.local_joins pf pg overlap)
      (M.local_hit zg zp inz) seen
    obtain ⟨x,xx⟩ := pf
    have old := (mem_filter.1 xx).2
    have gfit := (M.local_has (M.as_child zg zp)).1 inz
    have supports := old.2.2.2.2
    have pos : (M.pieces B k P).Nonempty := by
      refine ⟨z,mem_filter.2 ⟨mem_range.2 zg,zg,old.2.1,zp,Band.within_trans gfit gb,?_⟩⟩
      exact supports.imp_right (fun no pp=>no (Band.within_trans pp bf))
    refine ⟨M.localBand k P B,mem_image.2 ⟨B,mem_filter.2 ⟨bm,pos⟩,rfl⟩,M.local_mono gb,M.local_mono bf⟩
  virgin := by
    intro s t i Y st queried mem has
    obtain ⟨F,fm,_,rfl⟩ := H.pull_active M mem
    obtain ⟨x,xg,xp,rfl,q⟩ := queried
    exact H.virgin s t x F st q fm (M.local_hit xg xp has)

#print axioms project
end Windows
end
end SplayLaminar
