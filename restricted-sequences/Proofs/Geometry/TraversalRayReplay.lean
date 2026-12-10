import Geometry.TraversalSchedule
import Geometry.ArmEquivalence
namespace DequeTraversal.Trace
open DequeHeights DequeEquiv DequeSplit
variable {n : Nat} (A : Trace n)
attribute [local instance] Classical.propDecidable

noncomputable def window (t b k : Nat) : List Int :=
  List.ofFn (fun i : Fin k => A.before t (b+i.val))

@[simp] theorem window_length (t b k) : (A.window t b k).length=k := by simp [window]

theorem window_height {t b k i} (h:i<k) :
    atHeight (A.window t b k) i=A.before t (b+i) := by
  simp [atHeight,window,h]

theorem window_reverse {t b k i} (h:i<k) :
    atHeight (A.window t b k).reverse i=A.before t (b+k-1-i) := by
  have hi : i<(A.window t b k).reverse.length := by simpa
  simp only [atHeight,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_reverse]
  simp only [window,List.length_ofFn,List.getElem_ofFn]
  congr 1; omega

theorem window_split (t b l r : Nat) :
    A.window t b (l+1+r) = A.window t b l ++ A.before t (b+l)::A.window t (b+l+1) r := by
  apply List.ext_getElem (by simp; omega)
  intro i hi hj
  by_cases h : i<l
  · rw [List.getElem_append_left (by simpa using h)]
    simp [window]
  · have le : (A.window t b l).length≤i := by simp; omega
    rw [List.getElem_append_right le]
    by_cases eq : i=l
    · subst i; simp [window]
    · have ne : i-l≠0 := by omega
      simp only [List.getElem_cons,dite_eq_right ne,window,List.getElem_ofFn,List.length_ofFn]
      congr 1; omega

theorem ray_right {t b l r i} (comp : A.Component t b (l+1+r)) (tv:t<n)
    (piv : A.src t=b+l) (hi:i<r) :
    (NearRecord (atHeight (A.window t (b+l+1) r)) i ∧
      min (A.rightCut t) (A.before t (b+l)) < atHeight (A.window t (b+l+1) r) i) ↔
      A.Hit t (b+l+1+i) := by
  have reach := (A.component_reach comp (x:=A.src t) (y:=b+l+1+i) (by omega) (by omega)).mpr (by omega)
  rw [A.window_height hi]
  constructor
  · rintro ⟨test,cut⟩
    refine ⟨tv,reach,Or.inr (Or.inl ⟨by omega,by simpa [piv] using cut,?_⟩)⟩
    intro z lo zr
    let j := z-(b+l+1)
    have ji : j<i := by dsimp [j]; omega
    have eq : b+l+1+j=z := by dsimp [j]; omega
    have h := test j ji
    rwa [A.window_height (show j<r by omega),A.window_height hi,eq] at h
  · intro hit
    have direction := hit.2.2
    refine ⟨?_,?_⟩
    · intro j ji
      rw [A.window_height (show j<r by omega),A.window_height hi]
      exact A.hit_strict_interior hit (by omega) (by omega)
    · rcases direction with eq|⟨_,cut,_⟩|⟨lt,_,_⟩
      · omega
      · simpa [piv] using cut
      · omega

theorem ray_left {t b l r i} (comp : A.Component t b (l+1+r)) (tv:t<n)
    (piv : A.src t=b+l) (hi:i<l) :
    (NearRecord (atHeight (A.window t b l).reverse) i ∧
      min (A.leftCut t) (A.before t (b+l)) < atHeight (A.window t b l).reverse i) ↔
      A.Hit t (b+l-1-i) := by
  have reach := (A.component_reach comp (x:=A.src t) (y:=b+l-1-i) (by omega) (by omega)).mpr (by omega)
  rw [A.window_reverse hi]
  constructor
  · rintro ⟨test,cut⟩
    refine ⟨tv,reach,Or.inr (Or.inr ⟨by omega,by simpa [piv] using cut,?_⟩)⟩
    intro z lo zr
    let j := b+l-1-z
    have ji : j<i := by dsimp [j]; omega
    have eq : b+l-1-j=z := by dsimp [j]; omega
    have h := test j ji
    rwa [A.window_reverse (show j<l by omega),A.window_reverse hi,eq] at h
  · intro hit
    have direction := hit.2.2
    refine ⟨?_,?_⟩
    · intro j ji
      rw [A.window_reverse (show j<l by omega),A.window_reverse hi]
      exact A.hit_strict_interior hit (by omega) (by omega)
    · rcases direction with eq|⟨lt,_,_⟩|⟨_,cut,_⟩
      · omega
      · omega
      · simpa [piv] using cut

theorem scan_right {t b l r} (comp : A.Component t b (l+1+r)) (tv:t<n)
    (piv : A.src t=b+l) :
    scanFrom (stamp t) (min (A.rightCut t) (A.before t (b+l))) (A.window t (b+l+1) r) =
      A.window (t+1) (b+l+1) r := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hr : i<r := by simpa using hj
  have h := scanFrom_at (stamp t) (min (A.rightCut t) (A.before t (b+l))) (A.window t (b+l+1) r) i (by simpa)
  rw [A.window_height hr] at h
  have iff := A.ray_right comp tv piv hr
  rw [A.window_height hr] at iff
  have eq : atHeight (scanFrom (stamp t) (min (A.rightCut t) (A.before t (b+l))) (A.window t (b+l+1) r)) i = A.before (t+1) (b+l+1+i) := by
    by_cases yes : A.Hit t (b+l+1+i)
    · simpa only [ite_eq_left (iff.mpr yes),A.stamp_of_hit yes] using h
    · simpa only [ite_eq_right (fun hh => yes (iff.mp hh)),A.no_update yes] using h
  rw [←A.window_height (t:=t+1) (b:=b+l+1) hr] at eq
  simpa only [atHeight,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using eq

theorem scan_left {t b l r} (comp : A.Component t b (l+1+r)) (tv:t<n)
    (piv : A.src t=b+l) :
    scanBack (stamp t) (min (A.leftCut t) (A.before t (b+l))) (A.window t b l) =
      A.window (t+1) b l := by
  apply List.reverse_inj.mp
  simp only [scanBack,List.reverse_reverse]
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hl : i<l := by simpa using hj
  have h := scanFrom_at (stamp t) (min (A.leftCut t) (A.before t (b+l))) (A.window t b l).reverse i (by simpa)
  rw [A.window_reverse hl] at h
  have iff := A.ray_left comp tv piv hl
  rw [A.window_reverse hl] at iff
  have eq : atHeight (scanFrom (stamp t) (min (A.leftCut t) (A.before t (b+l))) (A.window t b l).reverse) i=A.before (t+1) (b+l-1-i) := by
    by_cases yes : A.Hit t (b+l-1-i)
    · simpa only [ite_eq_left (iff.mpr yes),A.stamp_of_hit yes] using h
    · simpa only [ite_eq_right (fun hh => yes (iff.mp hh)),A.no_update yes] using h
  rw [←A.window_reverse (t:=t+1) (b:=b) hl] at eq
  simpa only [atHeight,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using eq

end DequeTraversal.Trace
