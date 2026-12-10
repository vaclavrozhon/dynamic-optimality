import Geometry.InitialTree
import Geometry.PathLinear

/-! Realize literal historical rectangle rows for each requested search
rank on a prescribed fixed dictionary. The path permutation is specified
only by the sequence of extreme choices in its as-yet-unvisited interval. -/
namespace DequePathSearch
open DequeGeometry

theorem ranks_size (l n : Nat) (ds : List Bool) : (ranks l n ds).length=ds.length := by
  induction ds generalizing l n with
  | nil => rfl
  | cons d ds ih => simp [ranks,ih]

theorem ranks_between (l n : Nat) (ds : List Bool) (fit : ds.length≤n) :
    ∀x∈ranks l n ds, l≤x ∧ x<l+n := by
  induction ds generalizing l n with
  | nil => simp [ranks]
  | cons d ds ih =>
    have next : ds.length≤n-1 := by simp at fit; omega
    intro x hx
    cases d <;> simp only [ranks,Bool.false_eq_true,ite_false,ite_true,List.mem_cons] at hx
    · rcases hx with rfl|member
      · simp at fit; omega
      · have result := ih (l+1) (n-1) next x member; omega
    · rcases hx with rfl|member
      · simp at fit; omega
      · have result := ih l (n-1) next x member; omega

/-- The suffix may continue with any further searches; it preserves the
earlier history through the birth of its first row. -/
theorem realize_searches (H : History) (n : Nat) (keys : List Int) (D : Dictionary H n keys)
    (qs : List Nat) (legal : ∀i∈qs,i<keys.length) :
    ∃ G c, SamePast n H G ∧ HistoryRun G keys n qs c ∧
      ∀t, n≤t → t≤n+qs.length → Dictionary G t keys := by
  induction qs generalizing n H with
  | nil =>
    exact ⟨H,0,.refl ..,.nil ..,fun t a b => (show t=n by simp at b; omega) ▸ D⟩
  | cons i qs ih =>
    have ib := legal _ List.mem_cons_self
    let L := keys.take i
    let R := keys.drop (i+1)
    let p := keys[i]
    have eq : keys=L++p::R := by
      have step := List.take_concat_get ib
      have join := List.take_append_drop (i+1) keys
      dsimp [L,p,R]
      rw [←step] at join
      simpa only [List.concat_eq_append,List.append_assoc,List.singleton_append] using join.symm
    have size : L.length=i := by simp [L,Nat.min_eq_left (Nat.le_of_lt ib)]
    have pm : p∈keys := List.getElem_mem ..
    obtain ⟨J,past,stable,marks⟩ := append_search false H n D pm
    have DJ := past.dictionary D
    have after : Dictionary J (n+1) keys :=
      ⟨fun z=>(stable z).trans (DJ.active z),DJ.sorted⟩
    obtain ⟨G,c,history,rest,domains⟩ :=
      ih J (n+1) after (fun x h => legal x (List.mem_cons_of_mem _ h))
    have old := past.trans (history.restrict (show n≤n+1 by omega))
    have DG := old.dictionary D
    have now : IsGreedyRow false G p n := fun z =>
      ((history.marks n (by omega) z).symm.trans (marks z)).trans
        ((history.restrict (show n≤n+1 by omega)).hit false p z)
    refine ⟨G,markCount G n keys+c,old,?_,?_⟩
    · rw [←size]; exact .cons L p R eq DG now rest
    · intro t lo hi
      by_cases this : t=n
      · exact this ▸ DG
      · exact domains t (by omega) (by simp at hi; omega)

theorem HistoryRun.mark_cardinality {H : History} {n : Nat} {keys : List Int} {qs : List Nat} {c : Nat}
    (run : HistoryRun H keys n qs c) : ∃ps : List (Nat × Int), ps.Nodup ∧ ps.length=c ∧
      ∀j z,(j,z)∈ps ↔ n≤j ∧ j<n+qs.length ∧ H.mark z j := by
  induction run with
  | nil => exact ⟨[],by simp,rfl,by simp; omega⟩
  | @cons n qs c L p R xy D row _ ih =>
    obtain ⟨later,nd,fee,spec⟩ := ih
    have sup (z : Int) (m : H.mark z n) : z∈keys := by
      rcases (row z).mp m with rfl|⟨_,b,bn,_,_,active,_⟩
      · simp [xy]
      · exact (D.active _).mp (active n bn (Nat.le_refl _))
    let first := rowPoints H n keys
    have mem : ∀j z,(j,z)∈first↔j=n ∧ H.mark z n := fun _ _ => point_mem sup
    refine ⟨first++later,?_,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨point_nodup (D.sorted.imp (fun h => Int.ne_of_lt h)),nd,?_⟩
      rintro ⟨j,z⟩ early ⟨k,x⟩ late eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have := ((mem j z).mp early).1
      have := ((spec j z).mp late).1
      omega
    · simp [first,rowPoints,markCount,fee]
    · intro j z; rw [List.mem_append,mem,spec]
      simp only [List.length_cons]
      constructor
      · rintro (⟨rfl,h⟩|⟨l,r,h⟩) <;> exact ⟨by omega,by omega,h⟩
      · rintro ⟨lo,hi,mark⟩
        by_cases atN : j=n
        · exact Or.inl ⟨atN,atN ▸ mark⟩
        · exact Or.inr ⟨by omega,by omega,mark⟩

/-- A prescribed initial tree and the path's Boolean turn word suffice.
All searches retain the original dictionary, including previously visited
keys. The finite output enumerates every actual geometric touched point. -/
theorem path_from_tree (t : SearchTree) (order : t.Ordered) (ds : List Bool)
    (fits : ds.length≤t.inorder.length) :
    ∃ G c, ∃ ps : List (Nat × Int), SamePast t.height t.initialHistory G ∧
      HistoryRun G t.inorder t.height (ranks 0 t.inorder.length ds) c ∧
      (∀j,t.height≤j→j≤t.height+ds.length→Dictionary G j t.inorder) ∧
      ps.Nodup ∧ ps.length=c ∧ c≤dequeCoefficient*t.inorder.length+(dequeCoefficient+2)*ds.length ∧
      ∀j z,(j,z)∈ps ↔ t.height≤j ∧ j<t.height+ds.length ∧ G.mark z j := by
  have valid := ranks_between 0 _ ds fits
  obtain ⟨G,c,past,run,dictionaries⟩ := realize_searches t.initialHistory t.height t.inorder
    (t.initial_dictionary order) (ranks 0 t.inorder.length ds)
    (fun i hi => by simpa using (valid i hi).2)
  obtain ⟨ps,nd,fee,pts⟩ := run.mark_cardinality
  exact ⟨G,c,ps,past,run,by simpa [ranks_size] using dictionaries,nd,fee,
    linear_path run fits,by simpa [ranks_size] using pts⟩

end DequePathSearch
