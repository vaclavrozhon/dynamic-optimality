import Geometry.TraversalTerminalCalendar
import Geometry.TraversalTargetTariff
import Audits.TraversalReturnGraph
import Geometry.TraversalCorridor

/-! Raw contacts next to a sampled cohit admit an estimate with no fee
for the number of recipients. The direction of the cohit can be
fixed independently of the old source direction. -/
namespace DequeTraversal.Trace
open DequeTraversal.ReturnGraph DequeMatrix DequeOscMatrix DequeTraversalCorner Classical
noncomputable section
variable {n : Nat} {A : Trace n}

def SampleNeighbor (A : Trace n) (left : Bool) (H : List Nat) (p : Nat×Nat) : Prop :=
  ∃c∈H,if left then A.Adjacent p.1 c p.2 else A.Adjacent p.1 p.2 c

private theorem neighbors_separate {H : List Nat} (nd : H.Nodup) {left : Bool}
    {t x y : Nat} (xy : x<y) (hx : A.Hit t x) (hy : A.Hit t y)
    (nx : A.SampleNeighbor left H (t,x)) (ny : A.SampleNeighbor left H (t,y)) :
    rankPart H x<rankPart H y := by
  cases left with
  | true =>
    obtain ⟨c,hc,adj⟩:=ny
    simp only [ite_true] at adj
    have le : x≤c := by
      by_cases ok : x≤c
      · exact ok
      · exact False.elim (adj.between x (by omega) xy hx)
    exact Nat.lt_of_le_of_lt (rankPart_nondecreasing nd le) (rankPart_strict nd adj.ordered (.inl hc))
  | false =>
    obtain ⟨c,hc,adj⟩:=nx
    simp only [ite_false,Bool.false_eq_true] at adj
    have le : c≤y := by
      by_cases ok : c≤y
      · exact ok
      · exact False.elim (adj.between y xy (by omega) hy)
    exact Nat.lt_of_lt_of_le (rankPart_strict nd adj.ordered (.inr hc)) (rankPart_nondecreasing nd le)

private def targetPart (d : Bool) (H : List Nat) (y : Nat) :=
  if d then rankPart H y else (2*H.length+1)-rankPart H y

private def oldCol (d : Bool) (A : Trace n) (t : Nat) := if d then n-1-A.src t else A.src t

private theorem targetPart_bound (d : Bool) (H : List Nat) (y : Nat) :
    targetPart d H y<2*H.length+2 := by
  have lim:=rankPart_range H y
  cases d <;> simp [targetPart] <;> omega

private theorem targetPart_lifts {d : Bool} {H : List Nat} (nd : H.Nodup)
    {x y : Nat} (lt : targetPart d H x<targetPart d H y) : rayRank d x<rayRank d y := by
  have bx:=rankPart_range H x;have by':=rankPart_range H y
  cases d with
  | true =>
    simp [targetPart,rayRank] at lt ⊢
    by_cases ok : x<y
    · exact ok
    · have rev:=rankPart_nondecreasing nd (show y≤x by omega);omega
  | false =>
    simp [targetPart,rayRank] at lt ⊢
    by_cases ok : y<x
    · exact ok
    · have rev:=rankPart_nondecreasing nd (show x≤y by omega);omega

/-- The raw bin estimate applies to any set of actual contacts whose
source and target bin pairs are distinct. The maps need only preserve
the order of disjoint occupied bins, not distances or empty bins. -/
theorem ordered_raw_bin_tariff (A : Trace n) {d : Bool} (L : List (Nat×Nat))
    (rows cols K : Nat) (P : Nat×Nat→Nat×Nat) (nd : (L.map P).Nodup)
    (sites : ∀p∈L,A.RayHit (!d) p.1 p.2)
    (row : ∀p∈L,∀q∈L,(P p).1<(P q).1→rayRank d p.2<rayRank d q.2)
    (col : ∀p∈L,∀q∈L,(P p).2<(P q).2→rayRank d (A.src q.1)<rayRank d (A.src p.1))
    (bounds : ∀p∈L,(P p).1<rows ∧ (P p).2<cols)
    (light : ∀p∈L,(A.switchInto d p.2).length≤K) :
    L.length≤rectangleCoefficient*((K+2)*max rows cols) := by
  let m : Matrix:=fun i j=>decide (∃p∈L,P p=(i,j))
  have sub : L.map P⊆usedPairs m rows cols := by
    intro i hi
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hi
    apply List.mem_flatMap.mpr
    refine ⟨(P p).1,List.mem_range.mpr (bounds _ hp).1,List.mem_map.mpr ⟨(P p).2,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (bounds _ hp).2,decide_eq_true ⟨p,hp,rfl⟩⟩
  have owned:=nd.length_le_of_subset sub
  simp only [List.length_map,usedPairs_length] at owned
  let Mark:=DequeOscMatrix.Mark m rows cols
  have actual (z : Mark) : ∃p∈L,P p=(z.row,z.col):=of_decide_eq_true z.hit
  let val (z : Mark):=Classical.choose (actual z)
  have valid (z : Mark) : val z∈L ∧ P (val z)=(z.row,z.col):=Classical.choose_spec (actual z)
  let rep (z : Mark) : A.TerminalEntry d:=⟨(val z).1,(val z).2,sites _ (valid z).1⟩
  have row' (z w : Mark) (lt:z.row<w.row) : (rep z).row<(rep w).row := by
    apply TerminalEntry.row_lt.mpr;apply row _ (valid z).1 _ (valid w).1
    rw [(valid z).2,(valid w).2];exact lt
  have col' (z w : Mark) (lt:z.col<w.col) : (rep z).col<(rep w).col := by
    apply TerminalEntry.col_lt.mpr;apply col _ (valid z).1 _ (valid w).1
    rw [(valid z).2,(valid w).2];exact lt
  exact Nat.le_trans owned (A.terminal_calendar_rectangle rep row' col' (fun z=>light _ (valid z).1))

/-- Any actual family which uses each source and target rank-bin pair at most once. -/
theorem separated_raw_tariff (A : Trace n) {d : Bool} (L : List (Nat×Nat)) (S H : List Nat)
    (K : Nat) (nd : L.Nodup) (nh : H.Nodup)
    (sites : ∀p∈L,A.RayHit (!d) p.1 p.2)
    (src : ∀p∈L,A.src p.1∈S)
    (light : ∀p∈L,(A.switchInto d p.2).length≤K)
    (unique : ∀p∈L,∀q∈L,p.1=q.1→rankPart H p.2=rankPart H q.2→p.2=q.2) :
    L.length≤rectangleCoefficient*((K+2)*max (2*H.length+2) S.length) := by
  let C:=header (n:=n) (S.map fun v=> if d then n-1-v else v)
  let P (p : Nat×Nat) := (targetPart d H p.2,C.idxOf (oldCol d A p.1))
  let r:=2*H.length+2
  have headerBound : C.length≤S.length := by
    have h : C.Nodup:=(header_order _).imp Nat.ne_of_lt
    have sub : C⊆S.map (fun v=>if d then n-1-v else v) := fun _ mem=>(header_mem.mp mem).2
    simpa using h.length_le_of_subset sub
  have member (p : Nat×Nat) (mem : p∈L) : oldCol d A p.1∈C := by
    have bound:=A.src_bound p.1 (A.hit_time (sites p mem).1)
    apply header_mem.mpr
    refine ⟨?_,List.mem_map.mpr ⟨A.src p.1,src p mem,rfl⟩⟩
    cases d <;> simp [oldCol] <;> omega
  have inject (p q : Nat×Nat) (hp : p∈L) (hq : q∈L) (eq : P p=P q) : p=q := by
    obtain ⟨rows,cols⟩:=Prod.mk.inj eq
    have ca:=header_id (member p hp);have cb:=header_id (member q hq)
    have cel : oldCol d A p.1=oldCol d A q.1 := by
      have middle : C[C.idxOf (oldCol d A p.1)]'(List.idxOf_lt_length_of_mem (member p hp))=
          C[C.idxOf (oldCol d A q.1)]'(List.idxOf_lt_length_of_mem (member q hq)) := by simp [cols]
      exact ca.symm.trans (middle.trans cb)
    have tp:=A.hit_time (sites p hp).1;have tq:=A.hit_time (sites q hq).1
    have xp:=A.src_bound p.1 tp;have xq:=A.src_bound q.1 tq
    have date : p.1=q.1 := by
      apply A.src_inj _ _ tp tq
      cases d <;> simp [oldCol] at cel <;> omega
    have limP:=rankPart_range H p.2;have limQ:=rankPart_range H q.2
    have same : rankPart H p.2=rankPart H q.2 := by
      cases d <;> simp [targetPart] at rows <;> omega
    exact Prod.ext date (unique _ hp _ hq date same)
  have coded : (L.map P).Nodup:=List.pairwise_map.mpr
    (nd.imp_of_mem (fun hp hq ne eq=>ne (inject _ _ hp hq eq)))
  have rows (p) (_hp:p∈L) (q) (_hq:q∈L) (lt:(P p).1<(P q).1) :
      rayRank d p.2<rayRank d q.2 := targetPart_lifts nh lt
  have cols (p) (hp:p∈L) (q) (hq:q∈L) (lt:(P p).2<(P q).2) :
      rayRank d (A.src q.1)<rayRank d (A.src p.1) := by
    let a : A.TerminalEntry d:=⟨p.1,p.2,sites _ hp⟩
    let b : A.TerminalEntry d:=⟨q.1,q.2,sites _ hq⟩
    exact (TerminalEntry.col_lt (e:=a) (g:=b)).mp
      (header_rank (header_order _) (member _ hp) (member _ hq) lt)
  have bounds (p) (hp:p∈L) : (P p).1<r ∧ (P p).2<C.length :=
    ⟨targetPart_bound _ _ _,List.idxOf_lt_length_of_mem (member _ hp)⟩
  have count:=A.ordered_raw_bin_tariff L r C.length K P coded sites rows cols bounds light
  exact Nat.le_trans count (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp [r];omega)))

/-- For arbitrary source ranks and arbitrary sampled neighbors, count
ALL actual light recipients adjacent to a sample on the indicated side.
No assumptions about the next query, query orientation, or prior switches
of the sampled neighbor are needed. -/
theorem raw_neighbor_tariff (A : Trace n) {d left : Bool} (L : List (Nat×Nat)) (S H : List Nat)
    (K : Nat) (nd : L.Nodup) (nh : H.Nodup)
    (sites : ∀p∈L,A.RayHit (!d) p.1 p.2)
    (src : ∀p∈L,A.src p.1∈S)
    (light : ∀p∈L,(A.switchInto d p.2).length≤K)
    (guard : ∀p∈L,A.SampleNeighbor left H p) :
    L.length≤rectangleCoefficient*((K+2)*max (2*H.length+2) S.length) := by
  apply A.separated_raw_tariff L S H K nd nh sites src light
  intro p hp q hq date same
  have hitp: A.Hit q.1 p.2:=date ▸ (sites p hp).1
  have nextp: A.SampleNeighbor left H (q.1,p.2):=date ▸ guard _ hp
  rcases Nat.lt_trichotomy p.2 q.2 with lt|yes|gt
  · have h:=neighbors_separate nh lt hitp (sites _ hq).1 nextp (guard _ hq);omega
  · exact yes
  · have h:=neighbors_separate nh gt (sites _ hq).1 hitp (guard _ hq) nextp;omega

end
end DequeTraversal.Trace
