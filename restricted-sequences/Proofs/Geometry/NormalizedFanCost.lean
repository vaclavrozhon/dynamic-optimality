import Geometry.NormalizedFan

/-! Actual near and far hit multiplicity from raw unordered-in-time physical
adjacencies. Only the final two keys of each scan can escape the injection. -/
namespace DequeArm.Arm

private def leadingPairs : List Nat → List (Nat × Nat)
  | p :: z :: e :: rest => (p,z) :: leadingPairs (z::e::rest)
  | [] => []
  | [_] => []
  | [_,_] => []

private theorem leading_length (xs : List Nat) : xs.length ≤ (leadingPairs xs).length+2 := by
  induction xs using leadingPairs.induct <;> simp_all [leadingPairs] <;> omega

private theorem leading_spec {xs : List Nat} (ord : xs.Pairwise (·<·)) {p z : Nat}
    (m : (p,z)∈ leadingPairs xs) : p<z ∧ p∈xs ∧ z∈xs ∧ (∀ w, p<w → w<z → w∉xs) ∧
      ∃e∈xs,z<e := by
  induction xs using leadingPairs.induct with
  | case1 a b e rest ih =>
    have a0 := (List.pairwise_cons.mp ord).1
    have sortedB := (List.pairwise_cons.mp ord).2
    have b0 := (List.pairwise_cons.mp sortedB).1
    simp only [leadingPairs,List.mem_cons] at m
    rcases m with samen | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj samen
      refine ⟨a0 z (by simp),by simp,by simp,?_,e,by simp,b0 e (by simp)⟩
      intro w aw wb belongs
      rcases List.mem_cons.mp belongs with eq | tail
      · omega
      rcases List.mem_cons.mp tail with eq | tail
      · omega
      have := b0 w tail; omega
    · obtain ⟨pz,pm,zm,between,far, fe, zf⟩ := ih sortedB later
      refine ⟨pz,List.mem_cons_of_mem _ pm,List.mem_cons_of_mem _ zm,?_,far,List.mem_cons_of_mem _ fe,zf⟩
      intro w pw wz mem
      rcases List.mem_cons.mp mem with eq | sub
      · have := a0 p pm; omega
      · exact between w pw wz sub
  | case2 | case3 | case4 => simp [leadingPairs] at m

private theorem leading_nodup {xs : List Nat} (ord : xs.Pairwise (·<·)) :
    (leadingPairs xs).Nodup := by
  induction xs using leadingPairs.induct with
  | case1 a b e rest ih =>
    have first := (List.pairwise_cons.mp ord).1
    have tail := (List.pairwise_cons.mp ord).2
    simp only [leadingPairs,List.nodup_cons]
    refine ⟨?_,ih tail⟩
    intro dup
    have m := (leading_spec tail dup).2.1
    exact Nat.lt_irrefl _ (first _ m)
  | case2 | case3 | case4 => simp [leadingPairs]

variable (A : DequeArm.Arm)

private theorem scan_sorted (t : Nat) : (A.hits t).Pairwise (·<·) :=
  (A.sorted t).filter _

private theorem from_leading {p z t} (m : (p,z)∈leadingPairs (A.hits t)) :
    A.raw.AdjAt t p z ∧ ∃e, z<e ∧ A.raw.Hit t e := by
  obtain ⟨pz,ph,zh,between,e,eh,ze⟩ := leading_spec (A.scan_sorted t) m
  refine ⟨⟨pz,A.mem_hits.mp ph,A.mem_hits.mp zh,?_⟩,e,ze,A.mem_hits.mp eh⟩
  intro w pw wz hit
  exact between w pw wz (A.mem_hits.mpr hit)

/-- Co-stamping before and after z makes even another occurrence of p,z
impossible while p remains live. This works for a far as well as a near row. -/
theorem unique_supported_occurrence {p z e s u} (a : A.raw.AdjAt s p z)
    (ze : z<e) (outerHit : A.raw.Hit s e) (b : A.raw.AdjAt u p z) : ¬s<u := by
  intro su
  have lp := A.raw.live a.2.1; have le := A.raw.live outerHit
  have pr := (A.raw.parentInfo lp le (by have := a.1; omega)).1
  have up := (A.raw.live b.2.1).2.2
  have quiet := (A.raw.protected_interval a.2.1 outerHit (A.raw.live a.2.2.1) a.1 ze u su (by omega)).2 (by omega)
  exact quiet b.2.2.1

private theorem all_leading_nodup (ts : List Nat) (distinct : ts.Nodup) :
    (ts.flatMap fun t => leadingPairs (A.hits t)).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun t _ => leading_nodup (A.scan_sorted t),?_⟩
  refine List.Pairwise.imp ?_ distinct
  intro t u different x xt y yu same
  subst y
  obtain ⟨p,z⟩ := x
  obtain ⟨ac,e,ze,eh⟩ := A.from_leading xt
  obtain ⟨bc,f,zf,fh⟩ := A.from_leading yu
  have one := A.unique_supported_occurrence ac ze eh bc
  have two := A.unique_supported_occurrence bc zf fh ac
  omega

private theorem all_leading_length (ts : List Nat) :
    (ts.map (fun t => (A.hits t).length)).sum ≤
      (ts.flatMap (fun t => leadingPairs (A.hits t))).length+2*ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h := leading_length (A.hits t)
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- Bounds total actual hit volume on any distinct selected dates, for either
scan direction, by the number of covering raw directed pairs plus two per row. -/
theorem raw_cost_bound (ts : List Nat) (distinct : ts.Nodup) (edges : List (Nat × Nat))
    (cover : ∀ t∈ts, ∀ p z, A.raw.AdjAt t p z → (p,z)∈edges) :
    (ts.map (fun t => (A.hits t).length)).sum ≤ edges.length+2*ts.length := by
  have contained : (ts.flatMap (fun t => leadingPairs (A.hits t)))⊆edges := by
    rintro ⟨p,z⟩ present
    obtain ⟨t,mem,found⟩ := List.mem_flatMap.mp present
    exact cover t mem _ _ (A.from_leading found).1
  have count := (A.all_leading_nodup ts distinct).length_le_of_subset contained
  have total := A.all_leading_length ts
  omega

/-- Count any sorted physical scans whose nonterminal consecutive pair cannot
recur. This version is shared with the lower-cutoff static deletion model. -/
theorem count_sorted_pairs (scan:Nat→List Nat) (ord:∀t,(scan t).Pairwise (·<·))
    (inc:Nat→Nat→Nat→Prop)
    (realizes:∀{t p z},p<z→p∈scan t→z∈scan t→(∀w,p<w→w<z→w∉scan t)→inc t p z)
    (unique:∀{s u p z e},s<u→inc s p z→z<e→e∈scan s→¬inc u p z)
    (ts:List Nat) (distinct:ts.Nodup) (edges:List (Nat×Nat))
    (cover:∀t∈ts,∀p z,inc t p z→(p,z)∈edges) :
    (ts.map fun t=>(scan t).length).sum≤edges.length+2*ts.length := by
  have witness {t p z} (m:(p,z)∈leadingPairs (scan t)) :
      inc t p z ∧ ∃e∈scan t,z<e := by
    obtain ⟨pz,pm,zm,gap,rest⟩:=leading_spec (ord t) m
    exact ⟨realizes pz pm zm gap,rest⟩
  have nd:(ts.flatMap fun t=>leadingPairs (scan t)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun t _=>leading_nodup (ord t),List.Pairwise.imp ?_ distinct⟩
    intro t u ne x xt y yu eq; subst y
    obtain ⟨p,z⟩:=x
    obtain ⟨a,e,eh,ze⟩:=witness xt
    obtain ⟨b,f,fh,zf⟩:=witness yu
    by_cases lt:t<u
    · exact unique lt a ze eh b
    · exact unique (by omega) b zf fh a
  have sub:(ts.flatMap fun t=>leadingPairs (scan t))⊆edges := by
    rintro ⟨p,z⟩ mem
    obtain ⟨t,tm,found⟩:=List.mem_flatMap.mp mem
    exact cover t tm p z (witness found).1
  have count:=nd.length_le_of_subset sub
  have upper (dates:List Nat) : (dates.map fun t=>(scan t).length).sum ≤
      (dates.flatMap fun t=>leadingPairs (scan t)).length+2*dates.length := by
    induction dates with
    | nil=>simp
    | cons t rest ih=>
      have h:=leading_length (scan t)
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have bound:=upper ts
  omega

end DequeArm.Arm
