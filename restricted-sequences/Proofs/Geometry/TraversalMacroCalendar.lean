import Geometry.TraversalFarDomains
import Audits.TraversalCornerBound

/-! The exact rectangular calendar on a given finite set of true hit
witnesses. Source ranks and distinct nonempty sampled daughter signatures
are compressed independently. -/
namespace DequeTraversal.Trace
open DequeOscMatrix DequeMatrix DequeTraversalCorner Classical
noncomputable section
variable {n : Nat} {A : Trace n} {d : Bool}

namespace SpatialEntry

def sig (e : A.SpatialEntry d) (S : List Nat) := A.farSignature d S e.far

theorem sig_mem {S : List Nat} (e : A.SpatialEntry d) (inS : A.src e.near∈S) :
    A.src e.near∈e.sig S := A.signature_mem.mpr ⟨inS,A.own_far_domain e.mark⟩

theorem row_bound (e : A.SpatialEntry d) : e.row<n := by
  have h:=A.src_bound e.near (A.hit_time e.mark.1.1)
  cases d <;> simp [row] <;> omega

theorem col_bound (e : A.SpatialEntry d) : e.col<n := by
  have h:=A.src_bound e.far (A.hit_time e.mark.2.2.1.1)
  cases d <;> simp [col] <;> omega

theorem row_eq {e g : A.SpatialEntry d} (same : e.row=g.row) : e.near=g.near := by
  have et:=A.hit_time e.mark.1.1;have gt:=A.hit_time g.mark.1.1
  have evalid:=A.src_bound e.near et;have gvalid:=A.src_bound g.near gt
  apply A.src_inj _ _ et gt
  cases d <;> simp [row] at same <;> omega

theorem col_eq {e g : A.SpatialEntry d} (same : e.col=g.col) : e.far=g.far := by
  have et:=A.hit_time e.mark.2.2.1.1;have gt:=A.hit_time g.mark.2.2.1.1
  have evalid:=A.src_bound e.far et;have gvalid:=A.src_bound g.far gt
  apply A.src_inj _ _ et gt
  cases d <;> simp [col] at same <;> omega

theorem equal_site {e g : A.SpatialEntry d} (t : e.near=g.near) (y : e.key=g.key) : e=g := by
  have l:=(A.computed_run.mp e.mark).2;have r:=(A.computed_run.mp g.mark).2
  rw [t,y] at l
  have f:e.far=g.far:=Option.some.inj (l.symm.trans r)
  cases e;cases g;simp_all

end SpatialEntry

def header (vals : List Nat) := (List.range n).filter (fun j=>decide (j∈vals))

theorem header_mem {L : List Nat} {i : Nat} : i∈header (n:=n) L ↔ i<n ∧ i∈L := by
  simp [header]
theorem header_order (L : List Nat) : (header (n:=n) L).Pairwise (·<·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem header_id {L : List Nat} {v : Nat} (h : v∈L) :
    L[L.idxOf v]'(List.idxOf_lt_length_of_mem h)=v := by simp

theorem header_rank {L : List Nat} (sorted : L.Pairwise (·<·)) {a b : Nat}
    (ha : a∈L) (hb : b∈L) (lt : L.idxOf a<L.idxOf b) : a<b := by
  have h:=List.pairwise_iff_getElem.mp sorted (L.idxOf a) (L.idxOf b)
    (List.idxOf_lt_length_of_mem ha) (List.idxOf_lt_length_of_mem hb) lt
  simpa using h

def sigColumns (E : List (A.SpatialEntry d)) (S : List Nat) (C : List Nat) : List Nat :=
  (E.filter fun e=>decide (e.sig S=C)).map SpatialEntry.col

def groupStart (E : List (A.SpatialEntry d)) (S : List Nat) (C : List Nat) : Nat :=
  ((sigColumns E S C).min?).getD 0

private theorem start_spec {E : List (A.SpatialEntry d)} {S C : List Nat}
    (used : ∃e∈E,e.sig S=C) :
    (∃e∈E,e.sig S=C ∧ e.col=groupStart E S C) ∧
    ∀e∈E,e.sig S=C→groupStart E S C≤e.col := by
  let L:=sigColumns E S C
  have mem (j : Nat) : j∈L ↔ ∃e∈E,e.sig S=C ∧ e.col=j := by
    simp [L,sigColumns];constructor
    · rintro ⟨e,⟨he,hs⟩,eq⟩;exact ⟨e,he,hs,eq⟩
    · rintro ⟨e,he,hs,eq⟩;exact ⟨e,⟨he,hs⟩,eq⟩
  have nz : L≠[] := by
    obtain ⟨e,eh,es⟩:=used
    exact List.ne_nil_of_mem ((mem _).mpr ⟨e,eh,es,rfl⟩)
  have m : L.min?=some (L.min nz):=List.min?_eq_some_min nz
  have parts:=List.min?_eq_some_iff.mp m
  have id : groupStart E S C=L.min nz := by change L.min?.getD 0=_;rw [m];rfl
  rw [id]
  exact ⟨(mem _).mp parts.1,fun e eh es=>parts.2 _ ((mem _).mpr ⟨e,eh,es,rfl⟩)⟩

abbrev sourceHeaders (E : List (A.SpatialEntry d)) := header (n:=n) (E.map SpatialEntry.row)
abbrev farHeaders (E : List (A.SpatialEntry d)) (S : List Nat) :=
  header (n:=n) (E.map (fun e=>groupStart E S (e.sig S)))

private theorem start_bound {E : List (A.SpatialEntry d)} {S : List Nat} {e : A.SpatialEntry d} (h : e∈E) :
    groupStart E S (e.sig S)<n := by
  obtain ⟨a,_,_,eq⟩:=(start_spec (S:=S) ⟨e,h,rfl⟩).1
  rw [←eq];exact a.col_bound

private theorem source_member {E : List (A.SpatialEntry d)} {e : A.SpatialEntry d} (h : e∈E) :
    e.row∈sourceHeaders E := header_mem.mpr ⟨e.row_bound,List.mem_map_of_mem h⟩
private theorem far_member {E : List (A.SpatialEntry d)} {S : List Nat} {e : A.SpatialEntry d} (h : e∈E) :
    groupStart E S (e.sig S)∈farHeaders E S := header_mem.mpr ⟨start_bound h,List.mem_map_of_mem h⟩

private theorem start_injective {E : List (A.SpatialEntry d)} {S : List Nat} {e g : A.SpatialEntry d}
    (he : e∈E) (hg : g∈E) (eq : groupStart E S (e.sig S)=groupStart E S (g.sig S)) :
    e.sig S=g.sig S := by
  obtain ⟨p,_,pm,pe⟩:=(start_spec (S:=S) ⟨e,he,rfl⟩).1
  obtain ⟨q,_,qm,qe⟩:=(start_spec (S:=S) ⟨g,hg,rfl⟩).1
  have far:=SpatialEntry.col_eq (pe.trans (eq.trans qe.symm))
  unfold SpatialEntry.sig at *;rw [←pm,←qm,far]

private theorem start_lifts {E : List (A.SpatialEntry d)} {S : List Nat} {e g : A.SpatialEntry d}
    (valid : ∀s∈E,A.src s.near∈S) (he : e∈E) (hg : g∈E)
    (lt : groupStart E S (e.sig S)<groupStart E S (g.sig S)) : e.col<g.col := by
  obtain ⟨⟨p,hp,ps,pe⟩,pl⟩:=start_spec (S:=S) ⟨e,he,rfl⟩
  obtain ⟨⟨q,hq,qs,qe⟩,ql⟩:=start_spec (S:=S) ⟨g,hg,rfl⟩
  have jl:=ql g hg rfl
  by_cases ok : e.col<g.col
  · exact ok
  · have ord : p.col<q.col := by omega
    have es : e.sig S=p.sig S:=ps.symm
    have collide : g.sig S=e.sig S := by
      by_cases same : q.col=e.col
      · have far:=SpatialEntry.col_eq same
        rw [←qs];unfold SpatialEntry.sig;rw [far]
      · have low:=SpatialEntry.col_lt.mp (show q.col<e.col by omega)
        have hi:=SpatialEntry.col_lt.mp ord
        have eq:=A.signature_convex low hi es ⟨_,e.sig_mem (valid e he)⟩ ⟨_,q.sig_mem (valid q hq)⟩
        exact qs ▸ (eq.trans ps)
    rw [collide] at lt;omega

private theorem header_limits {E : List (A.SpatialEntry d)} {S : List Nat} (inS : ∀e∈E,A.src e.near∈S) :
    (sourceHeaders E).length≤S.length ∧ (farHeaders E S).length≤2*S.length := by
  have rows : sourceHeaders E ⊆ S.map (fun x=>if d then x else n-1-x) := by
    intro u hu
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp (header_mem.mp hu).2
    exact List.mem_map.mpr ⟨A.src e.near,inS e he,rfl⟩
  have rd := (header_order (n:=n) (E.map SpatialEntry.row)).imp Nat.ne_of_lt
  have count1 := (show (sourceHeaders E).Nodup from rd).length_le_of_subset rows
  let cs:=farHeaders E S
  have present {j : Nat} (hj : j∈cs) : ∃e∈E,groupStart E S (e.sig S)=j :=
    List.mem_map.mp (header_mem.mp hj).2
  let choose (j : Nat) : List Nat :=
    if h : j∈cs then (Classical.choose (present h)).sig S else []
  have chosen {j : Nat} (hj : j∈cs) :
      ∃e∈E,e.sig S=choose j ∧ groupStart E S (choose j)=j := by
    let e:=Classical.choose (present hj)
    have spec:=Classical.choose_spec (present hj)
    have eq : choose j=e.sig S := by simp [choose,e,hj]
    exact ⟨e,spec.1,eq.symm,eq ▸ spec.2⟩
  have injective {i j : Nat} (hi : i∈cs) (hj : j∈cs) (eq : choose i=choose j) : i=j := by
    obtain ⟨_,_,_,si⟩:=chosen hi;obtain ⟨_,_,_,sj⟩:=chosen hj
    rw [←si,←sj,eq]
  have cd : cs.Nodup:= (header_order _).imp Nat.ne_of_lt
  have nd : (cs.map choose).Nodup := List.pairwise_map.mpr
    (cd.imp_of_mem (fun ha hb neq eq=>neq (injective ha hb eq)))
  have good (C) (cm : C∈cs.map choose) : ∃f,C=A.farSignature d S f ∧ ∃s,s∈C := by
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp cm
    obtain ⟨e,he,es,_⟩:=chosen hj
    refine ⟨e.far,es.symm,A.src e.near,?_⟩
    rw [←es];exact e.sig_mem (inS e he)
  have count2:=A.signature_count (d:=d) (S:=S) _ nd good
  simpa [cs] using And.intro count1 count2

def macroPair (E : List (A.SpatialEntry d)) (S : List Nat) (e : A.SpatialEntry d) : Nat×Nat :=
  ((sourceHeaders E).idxOf e.row,(farHeaders E S).idxOf (groupStart E S (e.sig S)))

def macroMatrix (E : List (A.SpatialEntry d)) (S : List Nat) : Matrix :=
  fun i j=>decide (∃e∈E,macroPair E S e=(i,j))

theorem macro_budget {E : List (A.SpatialEntry d)} {S : List Nat} {K : Nat}
    (inS : ∀e∈E,A.src e.near∈S) (light : ∀e∈E,(A.switchInto d e.key).length≤K) :
    mass (macroMatrix E S) (sourceHeaders E).length (farHeaders E S).length≤
      rectangleCoefficient*((K+1)*(2*S.length)) := by
  let M:=DequeOscMatrix.Mark (macroMatrix E S) (sourceHeaders E).length (farHeaders E S).length
  have present (z : M) : ∃e∈E,macroPair E S e=(z.row,z.col) := of_decide_eq_true z.hit
  let f (z : M):=Classical.choose (present z)
  have ctx (z : M) : f z∈E ∧ macroPair E S (f z)=(z.row,z.col) := Classical.choose_spec (present z)
  have row (u v : M) (h : u.row<v.row) : (f u).row<(f v).row := by
    have r:=congrArg Prod.fst (ctx u).2;have s:=congrArg Prod.fst (ctx v).2
    apply header_rank (header_order _) (source_member (ctx u).1) (source_member (ctx v).1)
    change (macroPair E S (f u)).1<(macroPair E S (f v)).1
    rw [r,s];exact h
  have col (u v : M) (h : u.col<v.col) : (f u).col<(f v).col := by
    have r:=congrArg Prod.snd (ctx u).2;have s:=congrArg Prod.snd (ctx v).2
    apply start_lifts inS (ctx u).1 (ctx v).1
    apply header_rank (header_order _) (far_member (ctx u).1) (far_member (ctx v).1)
    change (macroPair E S (f u)).2<(macroPair E S (f v)).2
    rw [r,s];exact h
  have base:=A.physical_calendar_rectangle f row col (fun e=>light _ (ctx e).1)
  obtain ⟨small,other⟩:=header_limits inS
  exact Nat.le_trans base (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))


theorem macro_in_range {E : List (A.SpatialEntry d)} {S : List Nat} {e : A.SpatialEntry d} (h : e∈E) :
    (macroPair E S e).1<(sourceHeaders E).length ∧ (macroPair E S e).2<(farHeaders E S).length :=
  ⟨List.idxOf_lt_length_of_mem (source_member h),List.idxOf_lt_length_of_mem (far_member h)⟩

theorem macro_same {E : List (A.SpatialEntry d)} {S : List Nat} {e g : A.SpatialEntry d}
    (eh : e∈E) (gh : g∈E) (eq : macroPair E S e=macroPair E S g) :
    e.row=g.row ∧ e.sig S=g.sig S := by
  obtain ⟨x,y⟩:=Prod.mk.inj eq
  have eq_of_idx {L : List Nat} {x y : Nat} (hx : x∈L) (hy : y∈L) (same : L.idxOf x=L.idxOf y) : x=y := by
    have a:=header_id hx;have b:=header_id hy
    have e : L[L.idxOf x]'(List.idxOf_lt_length_of_mem hx)=L[L.idxOf y]'(List.idxOf_lt_length_of_mem hy) := by simp [same]
    exact a.symm.trans (e.trans b)
  exact ⟨eq_of_idx (source_member eh) (source_member gh) x,
    start_injective eh gh (eq_of_idx (far_member eh) (far_member gh) y)⟩

end
end DequeTraversal.Trace
