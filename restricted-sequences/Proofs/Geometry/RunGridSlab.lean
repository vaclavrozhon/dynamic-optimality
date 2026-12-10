import Geometry.RunSlab

/-! Convert the actual interior sites of a three-slot table to their
chronological chord incidences. The column predecessor is unique even
when two incidents choose different delivery slots of the same key. -/
namespace DequeRunSlab
open DequeGrid DequeRuns DequeRawSlab DequeOscillator

noncomputable def middle (G : Table) (q : Nat×Nat) : Site :=
  ⟨q.1/3,(prev (G.row q.1) q.2).getD 0,q.2⟩

noncomputable def turnList (G : Table) (h : Nat→Nat) (t : Nat) :=
  (G.turnSites h t).map (middle G)

theorem turn_iff {G : Table} {h : Nat→Nat} {t : Nat} {s : Site} :
    s∈turnList G h t ↔ ∃a,a<3*G.n ∧ s.p=a/3 ∧ s.z∈G.row a ∧
    ∃e, prev (G.row a) s.z=some s.c ∧ next (G.row a) s.z=some e ∧
    h s.z<t ∧ t≤h s.p ∧ t≤h s.c := by
  constructor
  · intro mem; obtain ⟨⟨a,z⟩,yes,rfl⟩:=List.mem_map.mp mem
    obtain ⟨bound,edge,c,e,old,more,low,hi,mid⟩:=Table.turn_mem.mp yes
    simpa [middle,old] using
      (show ∃a',a'<3*G.n ∧ a/3=a'/3 ∧ z∈G.row a' ∧ ∃e,
        prev (G.row a') z=some c ∧ next (G.row a') z=some e ∧
        h z<t ∧ t≤h (a/3) ∧ t≤h c from ⟨a,bound,rfl,edge,e,old,more,low,hi,mid⟩)
  · rintro ⟨a,bound,own,edge,e,old,more,low,hi,mid⟩
    refine List.mem_map.mpr ⟨(a,s.z),Table.turn_mem.mpr
      ⟨bound,edge,s.c,e,old,more,low,own ▸ hi,mid⟩,?_⟩
    cases s; simp [middle,old,←own]

private theorem turnDistinct (G : Table) (h : Nat→Nat) (t : Nat) : (turnList G h t).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (G.turn_nodup h t)
  rintro ⟨a,z⟩ ⟨b,y⟩ aa bb ne eq
  have ez:=congrArg Site.z eq
  change z=y at ez; subst y
  have ep:=congrArg Site.p eq
  obtain ⟨ab,az,_⟩:=Table.turn_mem.mp aa; obtain ⟨bc,bz,_⟩:=Table.turn_mem.mp bb
  have bound:=G.rowBound _ ab _ az
  have same:=G.uniqueOwner _ bound _ ((G.incidence _ ab _ bound).mp az)
    _ ((G.incidence _ bc _ bound).mp bz) ep
  exact ne (same ▸ rfl)

/-- Chronology needed independently of the combinatorial run-table count.
All hypotheses other than the calendar and row definition are local to
a single physical row neighbourhood. -/
structure GridInput (cal : Calendar) (G : Geometry cal) (T : Table) where
  dates : Nat→List Nat
  cover : ∀x t,cal.far x t→t∈dates x
  death : ∀x,cal.death x=x
  realFar : ∀x,(dates x).length>0→G.key x
  obs : ∀{a c z e},a<3*T.n→z∈T.row a→prev (T.row a) z=some c→next (T.row a) z=some e→
    cal.death z≠G.parentRow c→Nonempty (Observed G ⟨a/3,c,z⟩)

namespace GridInput
variable {cal : Calendar} {G : Geometry cal} {T : Table}

def F (I : GridInput cal G T) (x : Nat) := (I.dates x).length

noncomputable def atLevel (I : GridInput cal G T) (t : Nat) (pos : 0<t) : Input G (2^t) where
  high:=T.highKeys (Grid.logHeight I.F) t
  highValid:=by
    intro x hx; have h:=(Table.high_mem.mp hx).2; apply I.realFar; by_cases zero:I.F x=0
    · simp [Grid.logHeight,zero] at h; (first | change t≤0 at h | skip); omega
    · change 0<I.F x; omega
  sites:=turnList T (Grid.logHeight I.F) t
  distinct:=turnDistinct _ _ _
  dates:=I.dates
  coversFar:=I.cover
  leftHigh:=by
    intro s hs; obtain ⟨a,ha,eq,_,_,_,_,_,hi,_⟩:=turn_iff.mp hs
    exact Table.high_mem.mpr ⟨by omega,hi⟩
  rightHigh:=by
    intro s hs; obtain ⟨a,ha,_,_,_,prevC,_,_,_,hi⟩:=turn_iff.mp hs
    exact Table.high_mem.mpr ⟨T.rowBound _ ha _ (prev_mem prevC).1,hi⟩
  ordered:=by
    intro s hs; obtain ⟨a,ha,eq,_,_,prevC,_⟩:=turn_iff.mp hs
    simp only [I.death,eq]; exact T.ordered _ ha _ (prev_mem prevC).1
  low:=by
    intro s hs; obtain ⟨_,_,_,_,_,_,_,low,_⟩:=turn_iff.mp hs
    exact Nat.le_of_lt (Grid.less_activity low)
  rowUnique:=by
    rintro ⟨p,c,z⟩ hs ⟨p',c',z'⟩ ht ep ec
    dsimp only at ep ec; subst p';subst c'
    obtain ⟨a,ha,oa,za,_,ac,_⟩:=turn_iff.mp hs; obtain ⟨b,hb,ob,zb,_,bc,_⟩:=turn_iff.mp ht
    have aC:=(prev_mem ac).1; have bC:=(prev_mem bc).1
    have cb:=T.rowBound _ ha _ aC
    have eq:=T.uniqueOwner _ cb _ ((T.incidence _ ha _ cb).mp aC) _
      ((T.incidence _ hb _ cb).mp bC) (oa.symm.trans ob)
    subst b
    have l:=prev_next (T.rowsOrdered _ ha) za ac
    have r:=prev_next (T.rowsOrdered _ hb) zb bc
    have eqZ : z=z' := Option.some.inj (l.symm.trans r)
    exact eqZ ▸ rfl
  colUnique:=by
    rintro ⟨p,c,z⟩ hs ⟨p',c',z'⟩ ht ec ez
    dsimp only at ec ez;subst c';subst z'
    obtain ⟨a,ha,oa,za,e,ac,ae,_⟩:=turn_iff.mp hs
    obtain ⟨b,hb,ob,zb,f,bc,bf,_⟩:=turn_iff.mp ht
    obtain ⟨i,ai,ownI⟩:=T.aligned _ ha _ za c e ac ae
    obtain ⟨j,bj,ownJ⟩:=T.aligned _ hb _ zb c f bc bf
    have bound:=T.rowBound _ ha _ za
    have equal:=T.uniqueOwner _ bound _ (next_mem ai).1 _ (next_mem bj).1 (ownI.trans ownJ.symm)
    subst j
    have prior:=next_prev (T.colsOrdered _ bound) ((T.incidence _ ha _ bound).mp za) ai
    have late:=next_prev (T.colsOrdered _ bound) ((T.incidence _ hb _ bound).mp zb) bj
    have eq:= Option.some.inj (prior.symm.trans late)
    subst b
    have eqP : p=p' := oa.trans ob.symm
    exact eqP ▸ rfl
  observed:=by
    rintro ⟨p,c,z⟩ hs real
    obtain ⟨a,ha,oa,edge,e,ac,ae,_⟩:=turn_iff.mp hs
    change p=a/3 at oa
    rw [oa]
    exact I.obs ha edge ac ae real

theorem turns (I : GridInput cal G T) (t : Nat) (pos : 0<t) :
    (T.turnSites (Grid.logHeight I.F) t).length≤(1+12*DequeRawSlab.Input.squareConstant)*
      ((2^t+1)*(T.highKeys (Grid.logHeight I.F) t).length) := by
  simpa [atLevel,turnList] using (I.atLevel t pos).sites_bound

end GridInput
end DequeRunSlab
