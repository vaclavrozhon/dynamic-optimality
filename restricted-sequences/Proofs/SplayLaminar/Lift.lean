module
public import SplayLaminar.Single
import Mathlib.Tactic

/-! Every consecutive subrange of local labels is precisely an interval
of whole fine ranks in the original parent. Physical time is unchanged. -/
@[expose] public section
namespace SplayLaminar
open Finset Classical
noncomputable section
namespace Mesh
variable {g : Nat} (M : Mesh g)

theorem label_mono {k x y : Nat} (P : Band) (xy : x≤y) (yg : y<g) :
    M.label k x P ≤ M.label k y P := by
  have xg := xy.trans_lt yg
  have cell_le : (M.cell (k+1) x).lo ≤ (M.cell (k+1) y).lo := by
    by_contra! no
    have sorted := M.sorted_blocks (mem_image.2 ⟨y,mem_range.2 yg,rfl⟩)
      (mem_image.2 ⟨x,mem_range.2 xg,rfl⟩) no
    have atx := (M.inside (k+1) x xg).1
    have aty := (M.inside (k+1) y yg).2
    omega
  unfold label index
  apply card_le_card
  intro A am
  exact mem_filter.2 ⟨(mem_filter.1 am).1,(mem_filter.1 am).2.trans_le cell_le⟩

theorem in_block {k x : Nat} {P : Band} (mem : P∈M.blocks k) (px : P.Has x) :
    M.cell k x=P := by
  obtain ⟨z,zm,rfl⟩ := mem_image.1 mem
  exact M.const _ _ _ (mem_range.1 zm) px

theorem lift_range {k : Nat} {P U : Band} (valid : U.Valid (M.children k P).card) :
    ∃F : Band,F.Valid g ∧ F.Within P ∧ P∈M.blocks k ∧
      ∀x,x<g → M.cell k x=P → (F.Has x ↔ U.Has (M.label k x P)) := by
  obtain ⟨pos,hi⟩ := valid
  obtain ⟨L,lm,li⟩ := M.index_surj (pos.trans_le hi)
  have last : U.hi-1<(M.children k P).card := by omega
  obtain ⟨R,rm,ri⟩ := M.index_surj last
  have lr : L.lo≤R.lo := by
    by_contra! bad
    have contra := M.index_strict rm bad
    rw [ri,li] at contra
    omega
  have BL := (mem_filter.1 lm).1
  have BR := (mem_filter.1 rm).1
  have vl := M.block_valid BL
  have vr := M.block_valid BR
  let F : Band := ⟨L.lo,R.hi⟩
  have validF : F.Valid g := ⟨lr.trans_lt vr.1,vr.2⟩
  refine ⟨F,validF,⟨(M.child_within lm).1,(M.child_within rm).2⟩,?_,?_⟩
  · exact (mem_filter.1 lm).2 ▸ M.parent_mem BL
  · intro x xg xp
    have cx := M.as_child xg xp
    have liveR : R.hi-1<g := by have a:=vr.1;have c:=vr.2;omega
    have rightInside : R.Has (R.hi-1) := by
      have a:=vr.1
      exact ⟨by omega,by omega⟩
    have vL : M.label k L.lo P=U.lo := by
      simpa only [label,M.cell_at_lo BL] using li
    have vR : M.label k (R.hi-1) P=U.hi-1 := by
      simpa only [label,M.in_block BR rightInside] using ri
    constructor
    · intro fx
      obtain ⟨l,r⟩ := fx
      change L.lo≤x at l
      change x<R.hi at r
      have first := M.label_mono (k:=k) P l xg
      have second := M.label_mono (k:=k) P (x:=x) (show x≤R.hi-1 by omega) liveR
      rw [vL] at first
      rw [vR] at second
      exact ⟨first,by omega⟩
    · rintro ⟨low,high⟩
      change _≤M.index k P (M.cell (k+1) x) at low
      change M.index k P (M.cell (k+1) x)<_ at high
      constructor
      · change L.lo≤x
        by_contra! bad
        have smaller := M.index_strict cx ((M.inside (k+1) x xg).1.trans_lt bad)
        rw [li] at smaller
        omega
      · change x<R.hi
        by_contra! beyond
        have later : R.lo<(M.cell (k+1) x).lo := by
          by_contra! contra
          have xhi := (M.inside (k+1) x xg).2
          have rlo : (M.cell (k+1) x).Has R.lo := ⟨contra,vr.1.trans (beyond.trans_lt xhi)⟩
          have eq := (M.const (k+1) x R.lo xg rlo).symm.trans (M.cell_at_lo BR)
          rw [eq] at xhi
          omega
        have bigger := M.index_strict rm later
        rw [ri] at bigger
        omega

end Mesh
end
end SplayLaminar
