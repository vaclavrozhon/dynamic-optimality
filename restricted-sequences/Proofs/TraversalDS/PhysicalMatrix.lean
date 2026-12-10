module
public import TraversalDS.Formations

/-! Convert the actual chronological five-column prohibition into a
two-name five-formation bound on the very same finite matrix. Duplicate
names in the declared supports do not affect the physical number of cells. -/
@[expose] public section
namespace TraversalDS
open Classical
noncomputable section
section
attribute [local instance 10000] Classical.propDecidable

def listMatrix (rows cols : List Int) (es : List (Int×Int)) : Matrix Int :=
  ⟨rows.toFinset,cols.toFinset,fun x c=>(x,c)∈es⟩

theorem listMatrix_mass (rows cols : List Int) {es : List (Int×Int)} (nd : es.Nodup)
    (inSupport : ∀p∈es,p.1∈rows ∧ p.2∈cols) :
    (listMatrix rows cols es).mass=es.length := by
  let all:=es.toFinset
  have supports:(all : Set (Int×Int)).MapsTo Prod.snd (cols.toFinset : Set Int) := by
    intro p hp
    exact List.mem_toFinset.mpr (inSupport p (List.mem_toFinset.mp hp)).2
  have fibers:=Finset.card_eq_sum_card_fiberwise supports
  rw [←List.toFinset_card_of_nodup nd,show es.toFinset=all from rfl,fibers]
  unfold Matrix.mass
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.card_bij (fun x _=>(x,c))
  · intro x hx
    have h:(x,c)∈es:=(Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h,rfl⟩
  · intro a _ b _ eq;exact (Prod.mk.inj eq).1
  · rintro ⟨x,y⟩ m
    obtain ⟨mm,rfl⟩:=Finset.mem_filter.mp m
    have h:=List.mem_toFinset.mp mm
    exact ⟨x,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (inSupport _ h).1,h⟩,rfl⟩

end

theorem listMatrix_safe (rows cols : List Int) {es : List (Int×Int)}
    (noFive : ∀x y a b c d e : Int,x<y→a<b→b<c→c<d→d<e→
      (y,a)∈es→(x,b)∈es→(y,c)∈es→(x,d)∈es→(y,e)∈es→False) :
    (listMatrix rows cols es).Safe 5 := by
  intro x y ne w hw
  by_cases short:w.length<5
  · exact short
  · exfalso
    have lim:5≤w.length:=by omega
    have m (i : Nat) (hi:i<5):=hw.2 (w[i]'(by omega)) (List.getElem_mem (by omega))
    have ordered (i j : Nat) (ij:i<j) (lt:j<5) :
        Matrix.Before (w[i]'(by omega)) (w[j]'(by omega)) := by
      exact List.pairwise_iff_getElem.mp hw.1 i j (by omega) (by omega) ij
    have o1:=Matrix.before_iff.mp (ordered 0 1 (by decide) (by decide))
    have o2:=Matrix.before_iff.mp (ordered 1 2 (by decide) (by decide))
    have o3:=Matrix.before_iff.mp (ordered 2 3 (by decide) (by decide))
    have o4:=Matrix.before_iff.mp (ordered 3 4 (by decide) (by decide))
    have a:=m 0 (by decide);have b:=m 1 (by decide);have c:=m 2 (by decide)
    have d:=m 3 (by decide);have e:=m 4 (by decide)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact noFive x y _ _ _ _ _ lt o1.2.2.1 o2.2.1 o3.2.2.1 o4.2.1
        a.2.2.2 b.1.2.2 c.2.2.2 d.1.2.2 e.2.2.2
    · exact noFive y x _ _ _ _ _ gt o1.2.1 o2.2.2.1 o3.2.1 o4.2.2.1
        a.1.2.2 b.2.2.2 c.1.2.2 d.2.2.2 e.1.2.2

/-- An order-five formation bound on finite matrices yields the identical
rectangular tariff for the physical matrix of actual touches. -/
theorem lists_bound (B : Nat→Nat→Nat)
    (monotone : ∀a b c d,a≤c→b≤d→B a b≤B c d)
    (formation : ∀M : Matrix Int,M.Safe 5→M.mass≤B M.names.card M.cols.card) :
    ∀rows cols : List Int,∀es : List (Int×Int),es.Nodup→
    (∀p∈es,p.1∈rows ∧ p.2∈cols)→
    (∀x y a b c d e : Int,x<y→a<b→b<c→c<d→d<e→
      (y,a)∈es→(x,b)∈es→(y,c)∈es→(x,d)∈es→(y,e)∈es→False)→es.length≤B rows.length cols.length := by
  intro rows cols es nd support avoid
  have h:=formation _ (listMatrix_safe rows cols avoid)
  rw [listMatrix_mass rows cols nd support] at h
  apply h.trans
  apply monotone
  · exact @List.toFinset_card_le Int (fun a b=>Classical.propDecidable (a=b)) _
  · exact @List.toFinset_card_le Int (fun a b=>Classical.propDecidable (a=b)) _

#print axioms lists_bound
end
end TraversalDS
