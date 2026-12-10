module
public import TraversalDS.Grouping

/-! The number of local names sums without multiplicity. Each global
name can start and end in only one group; the middle-name census is
the mass of the contracted global matrix. -/
@[expose] public section
namespace TraversalDS.Matrix.Grouping
open Classical Finset
noncomputable section
variable {β : Type} [LinearOrder β] {M : Matrix β} (Q : Grouping M)

private def pairMap (p : β×β) := (Q.group p.1,Q.group p.2)

private theorem ungroup {a b : β×β} (h : Before (Q.pairMap a) (Q.pairMap b)) : Before a b := by
  rcases a with ⟨u,v⟩;rcases b with ⟨w,z⟩
  obtain ⟨uw,uz,vw,vz⟩ := before_iff.mp h
  change Q.group u<Q.group w at uw
  change Q.group u<Q.group z at uz
  change Q.group v<Q.group w at vw
  change Q.group v<Q.group z at vz
  exact before_iff.mpr ⟨Q.monotone.reflect_lt uw,Q.monotone.reflect_lt uz,
    Q.monotone.reflect_lt vw,Q.monotone.reflect_lt vz⟩

theorem safe_coarse {k : Nat} (safe : M.Safe k) : Q.coarse.Safe k := by
  intro x y ne w hw
  have produce : ∀v : List (Nat×Nat),Q.coarse.Word x y v →
      ∃z : List (β×β),z.map Q.pairMap=v ∧ M.Word x y z := by
    intro v hv
    induction v with
    | nil => exact ⟨[],rfl,by simp [Word]⟩
    | cons a tail ih =>
      have inTail : Q.coarse.Word x y tail :=
        ⟨(List.pairwise_cons.mp hv.1).2,fun t mt=>hv.2 t (List.mem_cons_of_mem a mt)⟩
      obtain ⟨zs,eq,good⟩ := ih inTail
      obtain ⟨cx,cy⟩ := hv.2 a List.mem_cons_self
      obtain ⟨xm,c,cm,cg,ch⟩ := Q.mem_seen.mp cx.2.2
      obtain ⟨ym,d,dm,dg,dh⟩ := Q.mem_seen.mp cy.2.2
      have ag : Q.pairMap (c,d)=a := Prod.ext cg dg
      refine ⟨(c,d)::zs,by simp [ag,eq],⟨List.Pairwise.cons ?_ good.1,?_⟩⟩
      · intro z mz
        have m : Q.pairMap z∈tail := eq ▸ List.mem_map_of_mem mz
        apply Q.ungroup
        rw [ag];exact (List.pairwise_cons.mp hv.1).1 _ m
      · intro z mz;rcases List.mem_cons.mp mz with rfl|m
        · exact ⟨⟨xm,cm,ch⟩,⟨ym,dm,dh⟩⟩
        · exact good.2 z m
  obtain ⟨z,eq,works⟩ := produce w hw
  rw [←eq,List.length_map]
  exact safe x y ne z works

theorem band_census : ∑i∈Q.labels,(Q.band i).card=M.cols.card := by
  exact (Finset.card_eq_sum_card_fiberwise (s:=M.cols) (t:=Q.labels) (f:=Q.group)
    (fun c mc=>Q.covers c mc)).symm

private theorem sum_unique (f : Nat→Finset Int) (U : Finset Int)
    (only : ∀i j x,x∈f i→x∈f j→i=j) (inc : ∀ i∈Q.labels,f i⊆U) :
    ∑i∈Q.labels,(f i).card≤U.card := by
  have dis : (Q.labels:Set Nat).PairwiseDisjoint f := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x xi xj;exact ne (only i j x xi xj)
  rw [←Finset.card_biUnion dis]
  exact Finset.card_le_card (by intro x m; obtain ⟨i,mi,xi⟩ := Finset.mem_biUnion.mp m;exact inc i mi xi)

theorem starts_census : ∑i∈Q.labels,(Q.starts i).card≤Q.globalNames.card :=
  Q.sum_unique Q.starts Q.globalNames (fun _ _ _=>Q.start_unique) (fun i _=>Q.start_global i)

theorem ends_census : ∑i∈Q.labels,(Q.ends i).card≤Q.globalNames.card :=
  Q.sum_unique Q.ends Q.globalNames (fun _ _ _=>Q.end_unique) (fun i _=>Q.end_global i)

theorem local_census : (∑i∈Q.labels,(Q.locals i).card)+Q.globalNames.card≤M.names.card := by
  have sub : ∀i∈Q.labels,Q.locals i⊆M.names\Q.globalNames := by
    intro i _ x m;exact Finset.mem_sdiff.mpr ⟨Q.local_sub i m,Q.local_not_global m⟩
  have e := Q.sum_unique Q.locals _ (fun _ _ _=>Q.local_unique) sub
  have eq := Finset.card_sdiff_add_card_eq_card Q.global_sub
  omega

theorem middle_census : (∑i∈Q.labels,(Q.mids i).card)≤Q.coarse.mass := by
  apply Finset.sum_le_sum
  intro i _;apply Finset.card_le_card
  intro x m
  exact Finset.mem_filter.mpr ⟨Q.mid_global i m,(Q.mem_mids.mp m).1⟩

theorem split_mass : M.mass≤
    (∑i∈Q.labels,(Q.on (Q.locals i) i).mass)+(∑i∈Q.labels,(Q.on (Q.starts i) i).mass)+
    (∑i∈Q.labels,(Q.on (Q.ends i) i).mass)+(∑i∈Q.labels,(Q.on (Q.mids i) i).mass) := by
  have fiber : M.mass=∑i∈Q.labels,∑c∈Q.band i,(M.colNames c).card := by
    exact (Finset.sum_fiberwise_of_maps_to (s:=M.cols) (t:=Q.labels) (g:=Q.group)
      (fun c mc=>Q.covers c mc) (fun c=>(M.colNames c).card)).symm
  rw [fiber,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [on,restrict,mass,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c mc
  let L := ((Q.on (Q.locals i) i).colNames c)
  let F := ((Q.on (Q.starts i) i).colNames c)
  let E := ((Q.on (Q.ends i) i).colNames c)
  let I := ((Q.on (Q.mids i) i).colNames c)
  have union : M.colNames c ⊆ L ∪ F ∪ E ∪ I := by
    intro x m
    have ⟨cross,hc⟩ := Finset.mem_filter.mp m
    have cg := Q.mem_band.mp mc
    have sees := Q.mem_seen.mpr ⟨cross,c,cg.1,cg.2,hc⟩
    simp only [Finset.mem_union]
    by_cases pre : Q.BeforeGroup i x
    · by_cases post : Q.AfterGroup i x
      · exact Or.inr (Finset.mem_filter.mpr ⟨Q.mem_mids.mpr ⟨sees,pre,post⟩,hc⟩)
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Q.mem_ends.mpr ⟨sees,pre,post⟩,hc⟩))
    · by_cases post : Q.AfterGroup i x
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Q.mem_starts.mpr ⟨sees,pre,post⟩,hc⟩)))
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Q.mem_locals.mpr ⟨sees,pre,post⟩,hc⟩)))
  have us := Finset.card_union_le L F
  have ue := Finset.card_union_le (L∪F) E
  have ui := Finset.card_union_le (L∪F∪E) I
  have all := Finset.card_le_card union
  change (M.colNames c).card≤L.card+F.card+E.card+I.card
  omega

theorem coarse_trivial : Q.coarse.mass≤Q.labels.card*Q.globalNames.card := by
  have h := Q.coarse.cover_mass (K:=Q.globalNames.card) (by
    intro i _;apply Finset.card_le_card;exact Finset.filter_subset _ _)
  simpa [coarse,Nat.mul_comm] using h

#print axioms split_mass
end
end TraversalDS.Matrix.Grouping
