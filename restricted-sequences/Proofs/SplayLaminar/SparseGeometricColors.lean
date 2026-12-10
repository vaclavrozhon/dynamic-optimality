import SplayLaminar.SparseProjection
import SplayLaminar.GeometricCost

/-! An order-preserving projection fixing the marked ranks expands each
physical rank color into at most three projected colors. This includes
the two endpoints of an original unqueried gap. -/
namespace SplayLaminar.Preorder.PartialExecution
open Finset Classical
noncomputable section

theorem fixed_color_distance {D:Finset Nat} {p:Nat→Nat} (mono:Monotone p) (fix:∀a∈D,p a=a) (y:Nat) :
    color D (p y) ≤ color D y+1 ∧ color D y ≤ color D (p y)+1 := by
  by_cases ym:y∈D
  · rw [fix y ym];omega
  have small (a:Nat) (am:a∈D) (ay:a<y) : a≤p y := fix a am ▸ mono ay.le
  have large (a:Nat) (am:a∈D) (ya:y<a) : p y≤a := fix a am ▸ mono ya.le
  have sub:D.filter (·<p y)⊆D.filter (·<y):=by
    intro a h
    obtain ⟨am,lt⟩:=mem_filter.1 h
    apply mem_filter.2 ⟨am,?_⟩
    by_contra! le
    have yes:y<a:=le.lt_of_ne (fun eq=>ym (eq ▸ am))
    exact lt.not_ge (large a am yes)
  have le:prior D (p y)≤prior D y:=card_le_card sub
  by_cases dest:p y∈D
  · have cov:D.filter (·<y)⊆insert (p y) (D.filter (·<p y)):=by
      intro a h
      obtain ⟨am,ay⟩:=mem_filter.1 h
      rcases (small a am ay).lt_or_eq with low|eq
      · exact mem_insert_of_mem (mem_filter.2 ⟨am,low⟩)
      · exact eq ▸ mem_insert_self _ _
    have hi:prior D y≤prior D (p y)+1:=(card_le_card cov).trans (card_insert_le ..)
    simp only [color,if_pos dest,if_neg ym,Nat.add_zero]
    omega
  · have rev:D.filter (·<y)⊆D.filter (·<p y):=by
      intro a h
      obtain ⟨am,lt⟩:=mem_filter.1 h
      exact mem_filter.2 ⟨am,(small a am lt).lt_of_ne (fun eq=>dest (eq ▸ am))⟩
    have eq:prior D (p y)=prior D y:=le_antisymm le (card_le_card rev)
    simp [color,ym,dest,eq]

theorem fixed_palette {D X:Finset Nat} {p:Nat→Nat} (mono:Monotone p) (fix:∀a∈D,p a=a) :
    (X.image (fun y=>color D (p y))).card ≤ 3*(X.image (color D)).card := by
  let N:=X.image (color D)
  let around:=fun c:Nat=>Icc (c-1) (c+1)
  have sub:X.image (fun y=>color D (p y))⊆N.biUnion around:=by
    intro a am
    obtain ⟨y,ym,rfl⟩:=mem_image.1 am
    have d:=fixed_color_distance mono fix y
    exact mem_biUnion.2 ⟨_,mem_image_of_mem _ ym,mem_Icc.2 ⟨by omega,d.1⟩⟩
  have per (c:Nat): (around c).card≤3:=by dsimp [around];rw [Nat.card_Icc];omega
  calc
    _ ≤ (N.biUnion around).card := card_le_card sub
    _ ≤ ∑c∈N,(around c).card :=card_biUnion_le
    _ ≤ ∑_∈N,3 :=sum_le_sum (fun c _=>per c)
    _ = _ :=by simp [N,Nat.mul_comm]

theorem projected_palette (E:PartialExecution) (pos:0<E.dates) {D X:Finset Nat}
    (sources:∀a∈D,a∈E.input) : (X.image (fun y=>color D (E.project pos y))).card ≤3*(X.image (color D)).card := by
  apply fixed_palette (E.project_mono pos)
  intro a am
  obtain ⟨t,tm,eq⟩:=E.skeleton.query_date (sources _ am)
  exact eq ▸ E.project_fixed pos ⟨t,tm⟩

#print axioms projected_palette
end
end SplayLaminar.Preorder.PartialExecution
