import Geometry.TraversalForkDelivery
import Audits.TraversalReturnGraph

/-! The true source population of all contacts whose opposite sponsor and
target are both sampled is linear in the number of sampled physical ranks. -/
namespace DequeTraversal.Trace
open Classical ReturnGraph
noncomputable section
variable {n : Nat} (A : Trace n)

def SplitSample (H : List Nat) (t : Nat) : Prop :=
  ∃l∈H,∃r∈H,l<A.src t ∧ A.src t<r ∧ A.Reach t l r

theorem split_sample_unique {H : List Nat} (nd : H.Nodup) {t v : Nat} (tv : t<v)
    (second : A.SplitSample H v) (same : rankPart H (A.src t)=rankPart H (A.src v)) : False := by
  obtain ⟨l,hl,r,hr,lt,gt,hit⟩:=second
  have insideL : l≤A.src t := by
    by_cases early : A.src t<l
    · have s:=rankPart_strict nd lt (Or.inl hl)
      have q:=rankPart_nondecreasing nd (Nat.le_of_lt early)
      omega
    · omega
  have insideR : A.src t≤r := by
    by_cases late : r<A.src t
    · have s:=rankPart_strict nd gt (Or.inr hr)
      have q:=rankPart_nondecreasing nd (Nat.le_of_lt late)
      omega
    · omega
  exact (hit (A.src t) (by omega) (by omega)).2 t tv rfl

def rightHigh (H : List Nat) (t : Nat) : Prop :=
  ∃y∈H,A.Hit t y ∧ A.src t<y ∧ A.leftSponsor t y∈H

private def target (H : List Nat) (t : Nat) := if e : A.rightHigh H t then e.choose else 0

private theorem target_good {H : List Nat} {t} (e : A.rightHigh H t) :
    A.target H t∈H ∧ A.Hit t (A.target H t) ∧ A.src t<A.target H t ∧ A.leftSponsor t (A.target H t)∈H := by
  simpa [target,e] using e.choose_spec

theorem boundary_unique {H : List Nat} {t v : Nat} (tv : t<v)
    (a : A.rightHigh H t) (b : A.rightHigh H v) (old : ¬A.SplitSample H t)
    (ot : A.src t∉H) (ov : A.src v∉H)
    (same : A.leftSponsor t (A.target H t)=A.leftSponsor v (A.target H v)) : False := by
  obtain ⟨mt,it,rt,ht⟩:=A.target_good a
  obtain ⟨mv,iv,rv,hv⟩:=A.target_good b
  let p:=A.leftSponsor t (A.target H t)
  have pt : p≠A.src t := fun e=>ot (e ▸ ht)
  have pv : p≠A.src v := fun e=>ov (e ▸ ht)
  have atT:=A.sponsor_left_span (p:=p) rfl pt
  have atV:=A.sponsor_left_span (p:=p) same.symm pv
  have xt:=atT.1
  have xv:=atV.1
  have reverse : A.src v<A.src t := by
    by_cases le : A.src t≤A.src v
    · exact False.elim ((atV.2.2 _ xt le).1.2 t tv rfl)
    · omega
  have yp : A.target H v<A.src t := by
    by_cases late : A.src t≤A.target H v
    · exact False.elim ((A.hit_reach iv (A.src t) (by omega) (by omega)).2 t tv rfl)
    · omega
  apply old
  refine ⟨_,mv,_,mt,yp,rt,?_⟩
  intro z lo hi
  by_cases left : z≤A.src t
  · exact (atT.2.2 z (by omega) left).1
  · exact A.hit_reach it z (by omega) (by omega)

/-- Three disjoint types, each drawn from at most a linear list. -/
private def ticket (H : List Nat) (t : Nat) : Sum Nat (Sum Nat Nat) :=
  if A.src t∈H then .inl (A.src t)
  else if A.SplitSample H t then .inr (.inl (rankPart H (A.src t)))
  else .inr (.inr (A.leftSponsor t (A.target H t)))

private def tickets (H : List Nat) : List (Sum Nat (Sum Nat Nat)) :=
  H.map Sum.inl ++ (List.range (2*H.length+2)).map (fun i=>.inr (.inl i)) ++ H.map (fun p=>.inr (.inr p))

theorem right_high_sources {H T : List Nat} (hn : H.Nodup) (tn : T.Nodup)
    (has : ∀t∈T,A.rightHigh H t) : T.length≤4*H.length+2 := by
  have different {t v : Nat} (tv : t<v) (a : A.rightHigh H t) (b : A.rightHigh H v)
      (eq : A.ticket H t=A.ticket H v) : False := by
    have ht:=(A.target_good a).2.1.1
    have hv:=(A.target_good b).2.1.1
    by_cases ot:A.src t∈H <;> by_cases ov:A.src v∈H <;>
      by_cases st:A.SplitSample H t <;> by_cases sv:A.SplitSample H v <;>
      simp [ticket,ot,ov,st,sv] at eq
    all_goals first
      | exact Nat.ne_of_lt tv (A.src_inj t v ht hv eq)
      | exact A.split_sample_unique hn tv sv eq
      | exact A.boundary_unique tv a b st ot ov eq
  have inj : (T.map (A.ticket H)).Nodup := List.pairwise_map.mpr
    (tn.imp_of_mem (fun ht hv ne eq=>by
      rcases Nat.lt_trichotomy _ _ with less|equal|more
      · exact different less (has _ ht) (has _ hv) eq
      · exact ne equal
      · exact different more (has _ hv) (has _ ht) eq.symm))
  have cap : T.map (A.ticket H)⊆tickets H := by
    intro c hc
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hc
    have targetIn:=(A.target_good (has t ht)).2.2.2
    have bound:=rankPart_range H (A.src t)
    by_cases ot:A.src t∈H <;> by_cases st:A.SplitSample H t <;>
      simp [ticket,tickets,ot,st,bound,targetIn]
  have bound:=inj.length_le_of_subset cap
  simp [tickets] at bound
  omega

theorem leftSponsor_le (t y : Nat) : A.leftSponsor t y≤A.src t := by
  by_cases eq : A.leftSponsor t y=A.src t
  · omega
  · exact Nat.le_of_lt (A.sponsor_left_span rfl eq).1

def leftHigh (H : List Nat) (t : Nat) : Prop :=
  ∃y∈H,A.Hit t y ∧ y<A.src t ∧ A.sponsor false t y∈H

theorem left_high_sources {H T : List Nat} (hn : H.Nodup) (inside : ∀x∈H,x<n) (tn : T.Nodup)
    (has : ∀t∈T,A.leftHigh H t) : T.length≤4*H.length+2 := by
  let H' := H.map (revRank n)
  have nd : H'.Nodup := List.pairwise_map.mpr (hn.imp_of_mem (fun hx hy ne eq=>by
    have :=inside _ hx
    have :=inside _ hy
    unfold revRank at eq
    omega))
  have good : ∀t∈T,A.mirror.rightHigh H' t := by
    intro t ht
    obtain ⟨y,yh,hit,ys,ph⟩:=has t ht
    have yn:=inside y yh
    have tv:=A.hit_time hit
    have sn:=A.src_bound t tv
    let q:=A.mirror.leftSponsor t (revRank n y)
    have qn : q<n := by
      have le:=A.mirror.leftSponsor_le t (revRank n y)
      have small:=A.mirror.src_bound t tv
      exact Nat.lt_of_le_of_lt le small
    refine ⟨revRank n y,List.mem_map_of_mem yh,(A.mirror_hit tv yn).mpr hit,?_,?_⟩
    · rw [mirror_src]
      unfold revRank
      omega
    · have h : revRank n q∈H := ph
      have m : revRank n (revRank n q)∈H' := List.mem_map_of_mem h
      simpa [rev_rev qn] using m
  simpa [H'] using A.mirror.right_high_sources nd tn good

theorem high_sources {H T : List Nat} (hn : H.Nodup) (inside : ∀x∈H,x<n) (tn : T.Nodup)
    (has : ∀t∈T,A.rightHigh H t ∨ A.leftHigh H t) : T.length≤8*H.length+4 := by
  let yes:=fun t=>decide (A.rightHigh H t)
  have qr:=A.right_high_sources (T:=T.filter yes) hn (tn.filter _) (by
    intro t m
    exact of_decide_eq_true (List.mem_filter.mp m).2)
  have ql:=A.left_high_sources (T:=T.filter (fun t=>!(yes t))) hn inside (tn.filter _) (by
    intro t m
    obtain ⟨ht,h⟩:=List.mem_filter.mp m
    exact (has t ht).resolve_left (by simpa [yes] using h))
  have splitSize (L : List Nat) : (L.filter yes).length+(L.filter (fun t=>!(yes t))).length=L.length := by
    induction L with
    | nil => simp
    | cons t L ih => cases e : yes t <;> simp [e] <;> omega
  have both:=splitSize T
  omega

end
end DequeTraversal.Trace
