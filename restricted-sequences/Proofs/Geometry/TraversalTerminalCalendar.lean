import Audits.TraversalCornerBound

/-! Terminal receipts admit every genuine opposite-source contact, even
if the same target has many later contacts before its own query.
Here the row rank is the target itself. Alternating flank recipients
therefore already surround the center in physical rank order. -/
namespace DequeTraversal.Trace
open DequeOscMatrix DequeMatrix DequeTraversalCorner Classical
noncomputable section
variable {n : Nat} (A : Trace n)

structure TerminalEntry (d : Bool) where
  far : Nat
  key : Nat
  mark : A.RayHit (!d) far key

namespace TerminalEntry
variable {A} {d : Bool}

def row (e : A.TerminalEntry d) : Nat := if d then e.key else n-1-e.key
def col (e : A.TerminalEntry d) : Nat := if d then n-1-A.src e.far else A.src e.far

theorem row_lt {e g : A.TerminalEntry d} :
    e.row<g.row ↔ rayRank d e.key<rayRank d g.key := by
  have a:=(A.hit_live e.mark.1).1;have b:=(A.hit_live g.mark.1).1
  cases d <;> simp [row,rayRank] <;> omega

theorem col_lt {e g : A.TerminalEntry d} :
    e.col<g.col ↔ rayRank d (A.src g.far)<rayRank d (A.src e.far) := by
  have a:=A.src_bound e.far (A.hit_time e.mark.1)
  have b:=A.src_bound g.far (A.hit_time g.mark.1)
  cases d <;> simp [col,rayRank] <;> omega

theorem toFar (e : A.TerminalEntry d) : rayRank d e.key<rayRank d (A.src e.far) := by
  have m:=e.mark.2
  cases d <;> simp [rayRank] at m ⊢ <;> omega

end TerminalEntry

abbrev TerminalPattern (d : Bool) := CornerPattern (@TerminalEntry.row n A d) TerminalEntry.col

theorem term_frame {d : Bool} (G : A.TerminalPattern d) {e : A.TerminalEntry d}
    (em : e∈G.sites) :
    rayRank d G.guard.key≤rayRank d e.key ∧ rayRank d e.key<rayRank d (A.src G.guard.far) ∧
    rayRank d (A.src G.guard.far)≤rayRank d (A.src e.far) ∧ e.far≤G.guard.far := by
  obtain ⟨rows,early,cols⟩:=G.sites_range em
  have reverse:=TerminalEntry.row_lt (e:=e) (g:=G.guard)
  have reach:=G.corner.toFar
  have stop:=TerminalEntry.row_lt.mp early
  have endC:=TerminalEntry.col_lt.mp G.cornerCol
  have mirror:=TerminalEntry.col_lt (e:=G.guard) (g:=e)
  have hi : rayRank d e.key<rayRank d (A.src G.guard.far) := by omega
  have sources : rayRank d (A.src G.guard.far)≤rayRank d (A.src e.far) := by omega
  refine ⟨by omega,hi,sources,?_⟩
  by_cases lt : rayRank d (A.src G.guard.far)<rayRank d (A.src e.far)
  · exact Nat.le_of_lt (A.calendar_far_order e.mark hi lt)
  · have eq : A.src G.guard.far=A.src e.far := by cases d <;> simp [rayRank] at lt sources <;> omega
    have dates:=A.src_inj _ _ (A.hit_time G.guard.mark.1) (A.hit_time e.mark.1) eq
    omega

theorem term_time {d : Bool} (G : A.TerminalPattern d) {e g : A.TerminalEntry d}
    (em : e∈G.sites) (gm : g∈G.sites) (cols : e.col<g.col) : e.far<g.far := by
  have key:=(A.term_frame G em).2.1
  have far:=(A.term_frame G gm).2.2.1
  exact A.calendar_far_order e.mark (Int.lt_of_lt_of_le key far) (TerminalEntry.col_lt.mp cols)

private theorem term_outer {d : Bool} (G : A.TerminalPattern d) {e g : A.TerminalEntry d}
    (em : e∈G.sites) (gm : g∈G.sites) {u : Nat} (up : u≤G.guard.far) :
    rayRank d (A.src u)<rayRank d e.key ∨ rayRank d g.key<rayRank d (A.src u) := by
  have lower:=(A.term_frame G em).1;have upper:=(A.term_frame G gm).2.1
  by_cases left : rayRank d (A.src u)<rayRank d e.key
  · exact Or.inl left
  · by_cases right : rayRank d g.key<rayRank d (A.src u)
    · exact Or.inr right
    · have low : min (A.src G.guard.far) G.guard.key≤A.src u := by
        cases d <;> simp [rayRank] at * <;> omega
      have high : A.src u≤max (A.src G.guard.far) G.guard.key := by
        cases d <;> simp [rayRank] at * <;> omega
      have live:=A.hit_reach G.guard.mark.1 (A.src u) low high
      by_cases eq : u=G.guard.far
      · subst u;omega
      · exact False.elim (live.2 u (by omega) rfl)

theorem term_center {d : Bool} (G : A.TerminalPattern d) : G.center∈G.sites := by
  simp [CornerPattern.sites]

private theorem term_flanks {d : Bool} (G : A.TerminalPattern d) {a : A.TerminalEntry d×A.TerminalEntry d}
    (h : a∈G.pairs) : rayRank d a.1.key<rayRank d G.center.key ∧ rayRank d G.center.key<rayRank d a.2.key := by
  have positions:=G.sideRows a h
  exact ⟨TerminalEntry.row_lt.mp positions.2.1,
    TerminalEntry.row_lt.mp (Nat.lt_trans G.centerRows positions.2.2)⟩

theorem term_far {d : Bool} (G : A.TerminalPattern d) {a : A.TerminalEntry d×A.TerminalEntry d}
    (h : a∈G.pairs) : ∃t,a.1.far<t ∧ t≤a.2.far ∧ A.RayHit (!d) t G.center.key := by
  obtain ⟨am,bm⟩:=G.side_sites h;obtain ⟨lx,xr⟩:=A.term_flanks G h
  obtain ⟨ab,bc⟩:=G.sideColumns a h
  have pq:=A.term_time G am bm ab;have qf:=A.term_time G bm (A.term_center G) bc
  have old:=(A.term_frame G (A.term_center G)).2.2.2
  exact A.calendar_three_key lx xr pq qf a.1.mark.1 a.2.mark.1 G.center.mark.1
    (fun u _ uf=>A.term_outer G am bm (by omega))

theorem term_near {d : Bool} (G : A.TerminalPattern d)
    {a b : A.TerminalEntry d×A.TerminalEntry d} (ha : a∈G.pairs) (hb : b∈G.pairs)
    (sep : a.2.col<b.1.col) : ∃t,a.2.far<t ∧ t<b.1.far ∧ A.RayHit d t G.center.key := by
  have am:=(G.side_sites ha).2;have bm:=(G.side_sites hb).1
  have left:=(A.term_flanks G hb).1;have right:=(A.term_flanks G ha).2
  have pq:=A.term_time G am bm sep
  have qf:=A.term_time G bm (A.term_center G) (Nat.lt_trans (G.sideColumns b hb).1 (G.sideColumns b hb).2)
  have old:=(A.term_frame G (A.term_center G)).2.2.2
  have invert (u v : Nat) : rayRank (!d) u<rayRank (!d) v ↔ rayRank d v<rayRank d u := by
    cases d <;> simp [rayRank]
  obtain ⟨t,pt,tq,h⟩:=A.calendar_three_key ((invert _ _).2 right) ((invert _ _).2 left) pq qf
    a.2.mark.1 b.1.mark.1 G.center.mark.1 (fun u _ uf=>by
      rcases A.term_outer G bm am (u:=u) (by omega) with low|high
      · exact Or.inr ((invert _ _).2 low)
      · exact Or.inl ((invert _ _).2 high))
  have ray : A.RayHit d t G.center.key:=by simpa using h
  refine ⟨t,pt,?_,ray⟩
  by_cases eq : t=b.1.far
  · subst t
    have large:=(A.term_frame G bm).2.2.1
    have key:=(A.term_frame G (A.term_center G)).2.1
    have toward:=ray.2;omega
  · omega

/-- A terminal center may have no final opposite-direction restart
before deletion. All the other forced excursions give actual switches. -/
theorem terminal_run_budget {d : Bool} (G : A.TerminalPattern d) :
    G.pairs.length≤(A.switchInto d G.center.key).length+1 := by
  let R (a : A.TerminalEntry d×A.TerminalEntry d) : Nat :=
    if h : a∈G.pairs then Classical.choose (A.term_far G h) else 0
  have stamp (a) (h : a∈G.pairs) : a.1.far<R a ∧ R a≤a.2.far ∧ A.RayHit (!d) (R a) G.center.key := by
    simpa [R,h] using Classical.choose_spec (A.term_far G h)
  let later (a : A.TerminalEntry d×A.TerminalEntry d) (t : Nat) := R a<t ∧ A.RayHit d t G.center.key
  let ticket (a : A.TerminalEntry d×A.TerminalEntry d) : Nat :=
    if h : ∃t,later a t then Classical.choose (leastDate h) else n
  have ticketStart (a) (h : a∈G.pairs) : R a<ticket a := by
    by_cases yes : ∃t,later a t
    · have v:=(Classical.choose_spec (leastDate yes)).1.1
      simpa [ticket,yes] using v
    · have v:=A.hit_time (stamp a h).2.2.1
      simpa [ticket,yes] using v
  have before (a) (t : Nat) (h : later a t) : ticket a≤t := by
    have present:∃u,later a u:=⟨t,h⟩
    have min:= (Classical.choose_spec (leastDate present)).2
    simp only [ticket,dite_eq_left present];by_cases lt:t<Classical.choose (leastDate present)
    · exact False.elim (min t lt h)
    · omega
  have ordered : (G.pairs.map ticket).Pairwise (·<·) := by
    apply List.pairwise_map.mpr;apply G.separated.imp_of_mem
    intro a b ha hb sep
    obtain ⟨t,qt,tp,hit⟩:=A.term_near G ha hb sep
    have a1:=stamp a ha;have b1:=stamp b hb
    have t1:=before a t ⟨by omega,hit⟩
    have t2:=ticketStart b hb;omega
  have valid : G.pairs.map ticket⊆n::A.switchInto d G.center.key := by
    intro i hi
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hi
    by_cases yes : ∃t,later a t
    · obtain ⟨t,qt,hit⟩:=yes
      have present:∃t,later a t:=⟨t,qt,hit⟩
      obtain ⟨v,vm,qv,minv⟩:=A.next_direction_change (stamp a ha).2.2 hit qt
      have may:=A.switchInto_mem.mp vm
      have small:=before a v ⟨qv,may.2⟩
      have actual:= (Classical.choose_spec (leastDate present)).1
      have eq : ticket a=v := by
        have bound:=minv _ actual.1 actual.2
        change (if h:∃u,later a u then Classical.choose (leastDate h) else n)=v
        simp only [ticket,dite_eq_left present] at small ⊢;omega
      exact List.mem_cons_of_mem _ (eq ▸ vm)
    · simp [ticket,yes]
  have nd:=(show (G.pairs.map ticket).Nodup from ordered.imp Nat.ne_of_lt)
  simpa using nd.length_le_of_subset valid

/-- Full arbitrary ordered OR contraction of the *actual raw
target-by-opposite-source incidence matrix*. Every valid opposite
mark at a future terminal is admissible, including marks well before
its last opposite contact. -/
theorem terminal_calendar_rectangle {d : Bool} {m : Matrix} {r c K : Nat}
    (rep : DequeOscMatrix.Mark m r c→A.TerminalEntry d)
    (row : ∀a b,a.row<b.row→(rep a).row<(rep b).row)
    (col : ∀a b,a.col<b.col→(rep a).col<(rep b).col)
    (light : ∀e,(A.switchInto d (rep e).key).length≤K) :
    mass m r c≤rectangleCoefficient*((K+2)*max r c) := by
  apply rectangle (by omega : 0<K+2)
  intro G freq
  let phys:=G.transport rep row col
  have upper:=A.terminal_run_budget phys
  have low : (A.switchInto d phys.center.key).length≤K:=light G.center
  have high : phys.pairs.length=K+2:=by simpa [phys,CornerPattern.transport,Pattern.transport] using freq
  omega

end
end DequeTraversal.Trace
