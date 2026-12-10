import Geometry.RawSlab
import Audits.GridTelescope

/-! Relate the chronological low-target receipts to the exact list of
negative units in the row-and-column telescope. -/
namespace DequeRawSlab
open DequeOscillator DequeGrid

/-- The previous target of p is the middle corner at an interior site. -/
def withMiddle (grid : Grid) (q : Nat×Nat) : Site :=
  ⟨q.1,(prev (grid.row q.1) q.2).getD 0,q.2⟩

def turnList (grid : Grid) (h : Nat→Nat) (t : Nat) :=
  (grid.turnSites h t).map (withMiddle grid)

theorem turn_iff {grid : Grid} {h : Nat→Nat} {t : Nat} {s : Site} :
    s∈turnList grid h t ↔ s.p<grid.n ∧ s.z∈grid.row s.p ∧
    ∃e, prev (grid.row s.p) s.z=some s.c ∧ next (grid.row s.p) s.z=some e ∧
    h s.z<t ∧ t≤h s.p ∧ t≤h s.c := by
  constructor
  · intro mem; obtain ⟨⟨p,z⟩,inside,rfl⟩:=List.mem_map.mp mem
    obtain ⟨hp,hz,c,e,left,right,low,hi,mid⟩:=Grid.turn_mem.mp inside
    simpa [withMiddle,left] using (show p<grid.n ∧ z∈grid.row p ∧
      ∃e, prev (grid.row p) z=some c ∧ next (grid.row p) z=some e ∧ h z<t ∧ t≤h p ∧ t≤h c from
      ⟨hp,hz,e,left,right,low,hi,mid⟩)
  · rintro ⟨hp,hz,e,left,right,low,hi,mid⟩
    refine List.mem_map.mpr ⟨(s.p,s.z),Grid.turn_mem.mpr ⟨hp,hz,s.c,e,left,right,low,hi,mid⟩,?_⟩
    cases s; simp [withMiddle,left]

private theorem turnDistinct (grid : Grid) (h : Nat→Nat) (t : Nat) : (turnList grid h t).Nodup := by
  apply List.pairwise_map.mpr; apply (grid.turn_nodup h t).imp
  intro a b ne eq; apply ne; exact congrArg (fun s : Site => (s.p,s.z)) eq

/-- A physical realization of a grid is only asked to produce individual
release rows and cold stamps for its true consecutive triples. -/
structure GridInput (cal : Calendar) (G : Geometry cal) (grid : Grid) where
  dates : Nat→List Nat
  cover : ∀x t,cal.far x t→t∈dates x
  deathKey : ∀x,cal.death x=x
  realFar : ∀x,(dates x).length>0→G.key x
  observations : ∀ {p c z e}, p<grid.n → z∈grid.row p →
    prev (grid.row p) z=some c → next (grid.row p) z=some e → cal.death z≠G.parentRow c →
    Nonempty (Observations G ⟨p,c,z⟩)

namespace GridInput
variable {cal : Calendar} {G : Geometry cal} {grid : Grid}

def F (I : GridInput cal G grid) (x : Nat) := (I.dates x).length

noncomputable def atLevel (I : GridInput cal G grid) (t : Nat) (pos : 0<t) : Input G (2^t) where
  high := grid.highKeys (Grid.logHeight I.F) t
  highValid := by
    intro x hx; have h:=(Grid.high_mem.mp hx).2; apply I.realFar; by_cases zero:I.F x=0
    · simp [Grid.logHeight,zero] at h; (first | change t≤0 at h | skip); omega
    · change 0<I.F x; omega
  sites:=turnList grid (Grid.logHeight I.F) t
  distinct:=turnDistinct _ _ _
  dates:=I.dates
  coversFar:=I.cover
  leftHigh:=by intro s hs; obtain ⟨hp,_,_,_,_,_,hi,_⟩:=turn_iff.mp hs; exact Grid.high_mem.mpr ⟨hp,hi⟩
  rightHigh:=by
    intro s hs; obtain ⟨hp,_,_,l,_,_,_,hc⟩:=turn_iff.mp hs
    exact Grid.high_mem.mpr ⟨grid.rowBound _ hp _ (prev_mem l).1,hc⟩
  ordered:=by
    intro s hs; obtain ⟨hp,_,_,l,_⟩:=turn_iff.mp hs
    simp only [I.deathKey]; exact grid.increasing _ hp _ (prev_mem l).1
  low:=by
    intro s hs; obtain ⟨_,_,_,_,_,low,_⟩:=turn_iff.mp hs
    exact Nat.le_of_lt (Grid.less_activity low)
  rowUnique:=by
    rintro ⟨p,c,z⟩ hs ⟨p',c',z'⟩ ht eqP eqC
    dsimp only at eqP eqC; subst p';subst c'
    obtain ⟨hp,hz,_,l,_⟩:=turn_iff.mp hs;obtain ⟨_,hzz,_,l',_⟩:=turn_iff.mp ht
    have a:=prev_next (grid.rowsOrdered _ hp) hz l
    have b:=prev_next (grid.rowsOrdered _ hp) hzz l'
    have eq : z=z' := Option.some.inj (a.symm.trans b)
    exact eq ▸ rfl
  colUnique:=by
    rintro ⟨p,c,z⟩ hs ⟨p',c',z'⟩ ht eqC eqZ
    dsimp only at eqC eqZ;subst c';subst z'
    obtain ⟨hp,hz,e,l,r,_⟩:=turn_iff.mp hs;obtain ⟨hp',hz',e',l',r',_⟩:=turn_iff.mp ht
    have bound:=grid.rowBound _ hp _ hz
    have ep:= (grid.incidence _ hp _ bound).mp hz; have ep':= (grid.incidence _ hp' _ bound).mp hz'
    have a:=next_prev (grid.colsOrdered _ bound) ep (grid.interior_neighbor hp hz l r)
    have b:=next_prev (grid.colsOrdered _ bound) ep' (grid.interior_neighbor hp' hz' l' r')
    have eq : p=p' := Option.some.inj (a.symm.trans b)
    exact eq ▸ rfl
  observed:=by
    rintro ⟨p,c,z⟩ hs proper
    obtain ⟨hp,hz,e,l,r,_⟩:=turn_iff.mp hs
    exact I.observations hp hz l r proper

/-- The literal turn list in the telescoping proof has exactly the slab
bound at every positive threshold. -/
theorem turns (I : GridInput cal G grid) (t : Nat) (pos : 0<t) :
    (grid.turnSites (Grid.logHeight I.F) t).length≤(1+6*Input.squareConstant)*
      ((2^t+1)*(grid.highKeys (Grid.logHeight I.F) t).length) := by
  simpa [atLevel,turnList] using (I.atLevel t pos).sites_bound

end GridInput
end DequeRawSlab
