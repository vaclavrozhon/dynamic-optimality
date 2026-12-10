import Geometry.RunGridSlab
import Geometry.UnderFan
import Geometry.UnderFarVolume

/-! The quantified two-run low-target estimate instantiated on the actual
underthreshold root-deletion arm. -/
namespace DequeUnder.Arm
open DequeGrid DequeRuns DequeRawSlab DequeOscillator
variable (A : DequeUnder.Arm)

noncomputable def runFan (n : Nat) : Fan where
  n:=n
  edge:=A.raw.Adj
  kind:=A.raw.kind
  small:=by intro p z _; unfold DequeStaticFan.Arm.kind; split <;> first | decide | split <;> decide
  increasing:=by rintro p z ⟨_,hit⟩; exact hit.1
  elbow:=by
    intro p c z e pc pz pe cz ze ec ez gap
    apply A.raw.local_elbow pc pz pe cz ze ec ez
    intro w cw wz hit
    exact gap w hit (A.raw.kind_between pc hit pz cw wz ec) cw wz

noncomputable def runTable (n : Nat) : Table := (A.runFan n).table

theorem slot_row {n a z : Nat} :
    z∈(A.runTable n).row a ↔ z<n ∧ A.raw.Adj (a/3) z ∧ a%3=A.raw.kind (a/3) z :=
  (A.runFan n).row_mem

noncomputable def fullFarDates (x : Nat) := A.farDates x (x+1)

@[simp] theorem fullFarDates_mem {x t : Nat} : t∈A.fullFarDates x ↔ A.Far x t := by
  rw [fullFarDates,farDates_mem]
  exact ⟨And.right,fun f=>⟨Nat.lt_trans (A.far_live f).2 (Nat.lt_succ_self _),f⟩⟩

private theorem parent_zero_or_greater (x : Nat) : A.stackParent x=0 ∨ x<A.stackParent x := by
  cases hs : A.keys (x+1) with
  | nil => exact Or.inl (by simp [stackParent,hs])
  | cons a xs =>
    have live : A.Live a (x+1) := A.inventory.mp (by simp [hs])
    have gt : x<a := live.2
    exact Or.inr (by simpa [stackParent,hs] using gt)

theorem underSibling {x y t : Nat} (ax : A.Live x t) (ay : A.Live y t)
    (eq : A.stackParent x=A.stackParent y) : x=y := by
  have sep (p q : Nat) (hp : A.Live p t) (hq : A.Live q t) (lt : p<q) : A.stackParent p≠A.stackParent q := by
    have kp:A.birth p<p:=Nat.lt_of_lt_of_le hp.1 hp.2
    have kq:A.birth q<q:=Nat.lt_of_lt_of_le hq.1 hq.2
    have info:=A.older_parent kp kq lt
    rcases A.parent_zero_or_greater q with zero|later <;> omega
  rcases Nat.lt_trichotomy x y with lt|same|gt
  · exact False.elim (sep _ _ ax ay lt eq)
  · exact same
  · exact False.elim (sep _ _ ay ax gt eq.symm)

noncomputable def runGeometry : Geometry A.calendar where
  key x:=A.birth x<x
  parentRow:=A.stackParent
  cohit:=A.raw.AdjAt
  crossing:=fun ac bd ab bc cd=>A.raw.crossing_strict ac bd ab bc cd
  liveSiblings:=fun _ _ bx dx byy dy eq=>A.underSibling ⟨bx,Nat.le_of_lt dx⟩ ⟨byy,Nat.le_of_lt dy⟩ eq
  farOffBirth:=by
    intro x y f ky far eq
    rcases far with ⟨cut,op,_⟩
    change f=A.birth y at eq; rw [eq,A.born_push ky] at op; contradiction
  farOffDeath:=by
    intro x y f ky far eq
    rcases far with ⟨cut,op,_⟩
    obtain ⟨near,rd⟩:=A.death_near ky
    change f=y at eq; rw [eq,rd] at op; contradiction

/-- The static run index determines the physical receipt row throughout
the slot, except in the isolated singleton slot which has no interiors. -/
def receiptRow (a : Nat) := if a%3=1 then a/3 else A.stackParent (a/3)

theorem slot_interior {n a c z e : Nat} (hz : z∈(A.runTable n).row a)
    (old : prev ((A.runTable n).row a) z=some c) (go : next ((A.runTable n).row a) z=some e) :
    A.raw.Adj (a/3) c ∧ A.raw.Adj (a/3) z ∧ A.raw.Adj (a/3) e ∧ c<z ∧ z<e ∧
    A.raw.kind (a/3) c=A.raw.kind (a/3) z ∧ A.raw.kind (a/3) z=A.raw.kind (a/3) e ∧
    (∀w,c<w→w<z→¬A.raw.Adj (a/3) w) ∧ A.raw.rowFor (a/3) z=A.receiptRow a := by
  obtain ⟨hc,cz⟩:=prev_mem old; obtain ⟨he,ze⟩:=next_mem go
  obtain ⟨_,pc,mc⟩:=A.slot_row.mp hc; obtain ⟨zb,pz,mz⟩:=A.slot_row.mp hz; obtain ⟨_,pe,me⟩:=A.slot_row.mp he
  have same:=mc.symm.trans mz
  refine ⟨pc,pz,pe,cz,ze,same,mz.symm.trans me,?_,?_⟩
  · intro w cw wz pw
    have wk:=A.raw.kind_between pc pw pz cw wz same
    have ord:=(A.runFan n).rowsOrdered a
    exact prev_gap ord old (A.slot_row.mpr ⟨Nat.lt_trans wz zb,pw,mz.trans wk.symm⟩) cw wz
  · obtain ⟨_,gt,_,_⟩:=A.raw.same_kind_info pc pz cz same
    have nz:z≠A.raw.parent (a/3):=Nat.ne_of_gt gt
    unfold DequeStaticFan.Arm.kind at mz
    by_cases h:A.raw.Hit (a/3) z
    · simp only [ite_eq_right nz,ite_eq_left h] at mz
      simp only [DequeStaticFan.Arm.rowFor,receiptRow,ite_eq_left h,mz,ite_true]
    · simp only [ite_eq_right nz,ite_eq_right h] at mz
      simp only [DequeStaticFan.Arm.rowFor,receiptRow,ite_eq_right h,mz]
      rfl

theorem one_site_receipt {n a z : Nat} (hz : z∈(A.runTable n).row a)
    (interior : (A.runTable n).interior a z) :
    ∃v : Entry A.calendar,v.row=A.receiptRow a ∧ v.key=z ∧
       A.calendar.birth (a/3)<v.date ∧ v.date<A.calendar.death (a/3) := by
  obtain ⟨c,e,old,go⟩:=Table.interior_iff.mp interior
  obtain ⟨⟨u,pc⟩,pz,⟨v,pe⟩,cz,ze,sc,se,gap,eq⟩:=A.slot_interior hz old go
  obtain ⟨_,hit,_,after,before,prior,born⟩:=A.site_contact pc pz pe cz ze sc se gap
  refine ⟨A.entry hit born,eq,rfl,?_,Nat.lt_trans before prior⟩
  exact Nat.lt_trans (A.raw.live pc.2.1).2.1 after

theorem run_observations {n a c z e : Nat} (hz : z∈(A.runTable n).row a)
    (old : prev ((A.runTable n).row a) z=some c) (go : next ((A.runTable n).row a) z=some e)
    (proper : z≠A.stackParent c) : Nonempty (DequeRunSlab.Observed A.runGeometry ⟨a/3,c,z⟩) := by
  obtain ⟨⟨u,pc⟩,pz,⟨v,pe⟩,cz,ze,sc,se,gap,_⟩:=A.slot_interior hz old go
  have ckey:=(A.raw.live pc.2.2.1).1
  have zkey:=(A.raw.live (Exists.choose_spec pz).2.2.1).1
  have parent:=A.older_parent ckey zkey cz
  obtain ⟨r,s,f,rChoice,sChoice,lr,rr,_,lf,rf,uf,fv,vp,br,bs⟩:=
    A.two_row_witness pc pz pe cz ze sc se gap (by omega)
  let le:=A.entry lr (lf ▸ br); let re:=A.entry rr (rf ▸ bs)
  have ed : le.date=f := lf
  refine ⟨{
    left:=le
    right:=re
    keyP:=rfl
    keyC:=rfl
    rowP:=rChoice
    rowC:=sChoice
    common:=lf.trans rf.symm
    oldCohit:=u
    oldEdge:=pc
    earlier:=ed ▸ uf
    livesP:=?_
    livesC:=?_ }⟩
  · exact ⟨Nat.lt_trans (A.raw.live pc.2.1).2.1 (ed ▸ uf),ed ▸ Nat.lt_trans fv vp⟩
  · exact ⟨Nat.lt_trans (A.raw.live pc.2.2.1).2.1 (ed ▸ uf),ed ▸ Nat.lt_trans (Nat.lt_trans fv vp) pc.1⟩

noncomputable def runGridInput (n : Nat) : DequeRunSlab.GridInput A.calendar A.runGeometry (A.runTable n) where
  dates:=A.fullFarDates
  cover:=fun _ _ f=>A.fullFarDates_mem.mpr f
  death:=fun _=>rfl
  realFar:=by
    intro x pos
    cases hs:A.fullFarDates x with
    | nil=>simp [hs] at pos
    | cons f fs=>have far:=A.fullFarDates_mem.mp (hs ▸ List.mem_cons_self)
                 have live:=A.far_live far;exact Nat.lt_trans live.1 live.2
  obs:=fun _ hz old go proper=>A.run_observations hz old go proper

theorem runSlabTurns (n t : Nat) (pos : 0<t) :
    ((A.runTable n).turnSites (Grid.logHeight (fun x=>(A.fullFarDates x).length)) t).length ≤
    (1+12*DequeRawSlab.Input.squareConstant)*((2^t+1)*
      ((A.runTable n).highKeys (Grid.logHeight (fun x=>(A.fullFarDates x).length)) t).length) :=
  (A.runGridInput n).turns t pos

end DequeUnder.Arm
