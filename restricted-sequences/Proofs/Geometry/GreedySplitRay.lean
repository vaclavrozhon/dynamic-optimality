import Geometry.GreedySplitFootprint
import Geometry.PathHistory

/-! Exact left- and right-ray implementation of the published empty-rectangle
predicate, on an arbitrary sorted current component and a possibly tied profile. -/
namespace DequeGeometry.GreedySplit
open GreedyStatic
noncomputable section
open Classical

private theorem ray_mark (right:Bool) (behind:List Int) (p:Int) (mid:List Int) (q:Int) (tail:List Int)
    (h:GreedyStatic.Profile)
    (ordered:(behind++(p::mid)++q::tail).Pairwise (ServingOrder right)) :
    Mark (fun z=>z∈behind++(p::mid)++q::tail) h p q ↔ ∀ z∈p::mid, h z<h q :=by
  obtain ⟨front,after,cross⟩:=List.pairwise_append.mp ordered
  obtain ⟨_,inside,across⟩:=List.pairwise_append.mp front
  have pq:=cross p (by simp) q (by simp)
  constructor
  · intro m z zm
    have zq:=cross z (by simp [zm]) q (by simp)
    have pz : keyCoordinate right p≤keyCoordinate right z:=by
      rcases List.mem_cons.mp zm with rfl|other
      · exact Int.le_refl _
      · exact Int.le_of_lt ((List.pairwise_cons.mp inside).1 z other)
    have bw:Between p q z:=(between_oriented right p q z).mpr (.inl ⟨pz,Int.le_of_lt zq⟩)
    apply m.2 z (List.mem_append_left _ (List.mem_append_right _ zm)) bw
    rintro rfl;exact Int.lt_irrefl _ zq
  · intro fee
    refine ⟨by simp,?_⟩
    intro z present bw ne
    simp only [List.mem_append] at present
    have pos:=(between_oriented right p q z).mp bw
    unfold Between at pos
    rcases present with (before|closer)|endPart
    · have zp:=across z before p (by simp)
      unfold ServingOrder at zp pq
      omega
    · exact fee z closer
    · rcases List.mem_cons.mp endPart with rfl|gt
      · exact (ne rfl).elim
      · have qz:=(List.pairwise_cons.mp after).1 z gt
        unfold ServingOrder at qz pq
        omega

theorem side_scan (right:Bool) (D:Keys) (h:GreedyStatic.Profile) (now:Int) (behind:List Int)
    (p:Int) (ray:List Int) (active:∀z,D z↔ z∈behind++p::ray)
    (ordered:(behind++p::ray).Pairwise (ServingOrder right)) :
    ray.map (fun z=>if Mark D h p z then now else h z)=
      DequeHeights.scanFrom now (h p) (ray.map h):=by
  apply scan_prefix h (Mark D h p) now ray [p] (h p) (by simp)
  intro mid q tail eq
  subst ray
  have keys:D=(fun z=>z∈behind++(p::mid)++q::tail):=by
    funext z;apply propext;simpa only [List.append_assoc,List.cons_append] using active z
  rw [keys]
  exact ray_mark right behind p mid q tail h (by simpa only [List.append_assoc,List.cons_append] using ordered)

theorem both_scans (h:GreedyStatic.Profile) (now:Int) (L:List Int) (p:Int) (R:List Int)
    (ord:(L++p::R).Pairwise (·<·)) :
    let f:=fun z=>if Mark (fun y=>y∈L++p::R) h p z then now else h z
    (L.map f).reverse=DequeHeights.scanFrom now (h p) (L.map h).reverse ∧
    R.map f=DequeHeights.scanFrom now (h p) (R.map h):=by
  have ro:(R.reverse++p::L.reverse).Pairwise (ServingOrder true):=by
    have o:=(List.pairwise_reverse (R:=ServingOrder true) (l:=L++p::R)).mpr
      (by simpa [ServingOrder,keyCoordinate] using ord)
    simpa [List.append_assoc] using o
  have l:=side_scan true (fun z=>z∈L++p::R) h now R.reverse p L.reverse
    (by intro z;simp [or_comm,or_left_comm,or_assoc]) ro
  exact ⟨by simpa only [List.map_reverse] using l,
    side_scan false _ h _ L p R (fun _=>Iff.rfl) ord⟩

end
end DequeGeometry.GreedySplit
