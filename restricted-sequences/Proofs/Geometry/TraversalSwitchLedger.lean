import Geometry.TraversalSwitchGroups

/-! Canonical previous dates, true sponsors and nonfinal entries in the two
bands on a real unary return. All selectors are proved to refer to actual
contacts; they impose no choice of tree or execution. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

def past (e : Nat × Nat) : Nat :=
  if h : A.Changed e.1 e.2 then Classical.choose h else 0

theorem past_spec {e : Nat × Nat} (h : A.Changed e.1 e.2) :
    A.Previous (A.past e) e.1 e.2 ∧
    ((A.src (A.past e)<e.2 ∧ e.2<A.src e.1) ∨ (A.src e.1<e.2 ∧ e.2<A.src (A.past e))) := by
  rw [past,dite_eq_left h]; exact Classical.choose_spec h

def HasOwner (e : Nat × Nat) := ∃p,A.Allocation (A.past e) e.1 e.2 p

def owner (e : Nat × Nat) : Nat :=
  if h : A.HasOwner e then Classical.choose h else 0

theorem owner_spec {e : Nat × Nat} (h : A.HasOwner e) :
    A.Allocation (A.past e) e.1 e.2 (A.owner e) := by
  rw [owner,dite_eq_left h]; exact Classical.choose_spec h

def Regular (e : Nat × Nat) : Prop := A.Changed e.1 e.2 ∧ ¬ A.ForkNear e.1 ∧ A.HasOwner e

def Charged (e : Nat × Nat) : Prop := A.Regular e ∧
  ∃z,A.Regular (e.1,z) ∧ A.owner (e.1,z)=A.owner e ∧ A.past e<A.past (e.1,z)

def Unowned (e : Nat × Nat) := ¬A.HasOwner e
def Last (e : Nat × Nat) := A.Regular e ∧ ¬A.Charged e

theorem same_group_time {e f : Nat × Nat} (a : A.Regular e) (b : A.Regular f)
    (owner : A.owner e=A.owner f) (past : A.past e=A.past f) : e=f := by
  have alloc:=A.owner_spec a.2.2
  have alloc':=A.owner_spec b.2.2
  rw [←owner,←past] at alloc'
  have sg:=A.allocated_side_unique alloc a.2.1 alloc' b.2.1
  have tgt:=Allocation.same_target A alloc alloc' sg
  have p1:=alloc.prior
  have p2:=alloc'.prior
  rw [←tgt] at p2
  have row:=A.previous_next_unique p1 p2
  exact Prod.ext row tgt

theorem same_group_side {e f : Nat × Nat} (a : A.Regular e) (b : A.Regular f)
    (owner : A.owner e=A.owner f) : A.side e.1 e.2=A.side f.1 f.2 := by
  have other:=A.owner_spec b.2.2
  rw [←owner] at other
  exact A.allocated_side_unique (A.owner_spec a.2.2) a.2.1 other b.2.1

theorem charged_excursion {e : Nat × Nat} (charged : A.Charged e) :
    A.Excursion (A.owner e) (A.past e) (A.side e.1 e.2) := by
  obtain ⟨good,z,reg,owner,later⟩:=charged
  have other:=A.owner_spec reg.2.2
  rw [owner] at other
  exact A.allocation_excursion (A.owner_spec good.2.2) other later (A.same_group_side good reg owner.symm)

def ticketCode (arg : (Nat × Nat) × Bool) : Nat × Nat :=
  if h : A.Charged arg.1 then Excursion.ticket A (A.charged_excursion h) arg.2 else (0,0)

theorem ticket_is_change {e : Nat × Nat} (paid : A.Charged e) (i : Bool) :
    A.ticketCode (e,i) ∈ A.switchSites := by
  simp only [ticketCode,dite_eq_left paid]
  exact A.ticket_valid _ _

theorem ticket_injective {e f : Nat × Nat} (first : A.Charged e) (second : A.Charged f)
    {i j : Bool} (eq : A.ticketCode (e,i)=A.ticketCode (f,j)) : (e,i)=(f,j) := by
  simp only [ticketCode,dite_eq_left first,dite_eq_left second] at eq
  have owner : A.owner e=A.owner f := (Prod.mk.inj eq).2
  have dir := A.same_group_side first.1 second.1 owner
  have prove {p q t u d k} (a : A.Excursion p t d) (b : A.Excursion q u k)
      (pq : p=q) (dk : d=k)
      (same : Excursion.ticket A a i=Excursion.ticket A b j) : t=u ∧ i=j := by
    subst q; subst k; exact A.tickets_separate a b same
  obtain ⟨date,bit⟩:=prove (A.charged_excursion first) (A.charged_excursion second) owner dir eq
  exact Prod.ext (A.same_group_time first.1 second.1 owner date) bit

def finalCode (e : Nat × Nat) := (e.1,decide (A.src e.1=A.owner e))

theorem final_injective {e f : Nat × Nat} (a : A.Last e) (b : A.Last f)
    (same : A.finalCode e=A.finalCode f) : e=f := by
  rcases e with ⟨u,y⟩;rcases f with ⟨v,z⟩
  obtain ⟨row,band⟩:=Prod.mk.inj same
  change u=v at row;subst v
  have ow:=A.two_owners_per_row (y:=y) (z:=z) (A.owner_spec (e:=(u,y)) a.1.2.2) (A.owner_spec (e:=(u,z)) b.1.2.2) a.1.2.1 band
  apply A.same_group_time a.1 b.1 ow
  by_cases lt : A.past (u,y)<A.past (u,z)
  · exact False.elim (a.2 ⟨a.1,z,b.1,ow.symm,lt⟩)
  by_cases gt : A.past (u,z)<A.past (u,y)
  · exact False.elim (b.2 ⟨b.1,y,a.1,ow,gt⟩)
  omega

def extremeCode (e : Nat × Nat) := (A.past e,A.side e.1 e.2)

theorem extreme_injective {e f : Nat × Nat} (a : A.Changed e.1 e.2) (ea : A.Unowned e)
    (b : A.Changed f.1 f.2) (eb : A.Unowned f) (same : A.extremeCode e=A.extremeCode f) : e=f := by
  obtain ⟨t,kind⟩:=Prod.mk.inj same
  change A.past e=A.past f at t
  change A.side e.1 e.2=A.side f.1 f.2 at kind
  obtain ⟨p,sg⟩:=A.past_spec a
  obtain ⟨q,tg⟩:=A.past_spec b
  rw [←t] at q tg
  have eq : e.2=f.2 := by
    rcases sg with ⟨oy,yu⟩ | ⟨uy,yo⟩ <;> rcases tg with ⟨oz,zv⟩ | ⟨vz,zo⟩
    · by_cases left : e.2<f.2
      · exact False.elim (ea (A.previous_left_sponsor p yu oy q.1 left))
      by_cases right : f.2<e.2
      · apply False.elim; apply eb
        rw [HasOwner,←t]
        exact A.previous_left_sponsor q zv oz p.1 right
      omega
    · simp [side,yu,show ¬ f.2<A.src f.1 by omega] at kind
    · simp [side,zv,show ¬ e.2<A.src e.1 by omega] at kind
    · by_cases left : e.2<f.2
      · apply False.elim;apply eb
        rw [HasOwner,←t]
        exact A.previous_right_sponsor q vz zo p.1 left
      by_cases right : f.2<e.2
      · exact False.elim (ea (A.previous_right_sponsor p uy yo q.1 right))
      omega
  rw [←eq] at q
  exact Prod.ext (A.previous_next_unique p q) eq

end
end DequeTraversal.Trace
