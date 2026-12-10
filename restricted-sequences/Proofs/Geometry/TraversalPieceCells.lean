import Geometry.TraversalPiecePorts
/-! Rank-labelled cells of an ancestor-closed piece. Each singleton gets the
rank of the actual retained pivot. Each passive child gets its own root rank. -/
namespace DequeSplit.Fringe.Cut
open DequeSplit

def labelledCells : Cut → Nat → List (Nat×Span)
  | .empty,_ => []
  | .port l _ _ r,b => [(b+l.size,⟨b,b+(l.size+1+r.size)⟩)]
  | .node l _ _ r,b =>
    let p:=b+l.fine.size
    l.labelledCells b ++ (p,⟨p,p+1⟩)::r.labelledCells (p+1)

def intervals (F : Cut) (b : Nat) := (F.labelledCells b).map Prod.snd

theorem cell_bounds (F : Cut) (b : Nat) {x : Nat×Span} (m : x∈F.labelledCells b) :
    b≤x.2.lo ∧ x.2.lo≤x.1 ∧ x.1<x.2.hi ∧ x.2.hi≤b+F.fine.size := by
  induction F generalizing b with
  | empty => simp [labelledCells] at m
  | port l s d r => simp only [labelledCells,List.mem_singleton] at m;subst x;simp [fine,Tree.size];omega
  | node l s d r il ir =>
    rcases List.mem_append.1 m with lm|m
    · have h:=il _ lm;simp only [fine,Tree.size];omega
    · rcases List.mem_cons.1 m with rfl|rm
      · simp [fine,Tree.size];omega
      · have h:=ir _ rm;simp only [fine,Tree.size];omega

theorem cells_separated (F : Cut) (b : Nat) :
    (F.intervals b).Pairwise (fun g h=>g.hi≤h.lo) := by
  induction F generalizing b with
  | empty | port => simp [intervals,labelledCells]
  | node l s d r il ir =>
    simp only [intervals,labelledCells,List.map_append,List.map_cons,List.pairwise_append,List.pairwise_cons]
    refine ⟨il b,⟨?_,ir _⟩,?_⟩
    · intro h hm;obtain ⟨z,m,rfl⟩:=List.mem_map.1 hm;exact (cell_bounds r _ m).1
    · intro g gm h hm
      obtain ⟨z,m,rfl⟩:=List.mem_map.1 gm
      have lo:=(cell_bounds l _ m).2.2.2
      rcases List.mem_cons.1 hm with rfl|hm
      · exact lo
      · obtain ⟨u,mu,rfl⟩:=List.mem_map.1 hm
        have := (cell_bounds r _ mu).1; omega

private theorem self_uniform {L : List Span} (sep : L.Pairwise (fun g h=>g.hi≤h.lo))
    {g : Span} (gm : g∈L) (ab : g.lo<g.hi) :
    Uniform L g.lo (g.hi-g.lo) := by
  have endp : g.lo+(g.hi-g.lo)=g.hi:=by omega
  unfold Uniform;rw [endp]
  induction L with
  | nil => simp at gm
  | cons a L ih =>
    obtain ⟨prior,rest⟩:=List.pairwise_cons.1 sep
    rcases List.mem_cons.1 gm with rfl|gm
    · have none : L.filter (fun h=>decide (h.lo<g.hi ∧ g.lo<h.hi))=[]:=by
        apply List.filter_eq_nil_iff.2
        intro h hm;have :=prior h hm;simp;omega
      rw [List.filter_cons_of_pos (by simpa using ab),none]; exact Nat.le_refl _
    · have h:=prior g gm
      simpa [List.filter_cons,show ¬(a.lo<g.hi ∧ g.lo<a.hi) by omega] using ih rest gm

private theorem admissible_of_cells (F : Cut) (b : Nat) (gs : List Span)
    (each : ∀g∈F.intervals b,Uniform gs g.lo (g.hi-g.lo)) :
    Admissible gs b F.widths := by
  induction F generalizing b with
  | empty => trivial
  | port l s d r =>
    have h:=each ⟨b,b+(l.size+1+r.size)⟩ (by simp [intervals,labelledCells])
    refine ⟨by omega,by simpa using h,trivial⟩
  | node l s d r il ir =>
    let p:=b+l.fine.size
    have expansion : (node l s d r).intervals b=l.intervals b++⟨p,p+1⟩::r.intervals (p+1):=by
      simp [intervals,labelledCells,p]
    rw [expansion] at each
    have left:=il b (fun g gm=>each g (List.mem_append_left _ gm))
    have right:=ir (p+1) (fun g gm=>each g (List.mem_append_right _ (List.mem_cons_of_mem _ gm)))
    have mid:=each ⟨p,p+1⟩ (List.mem_append_right _ List.mem_cons_self)
    apply left.append
    simpa [p] using (show Admissible gs p (1::r.widths) from ⟨by decide,by simpa using mid,right⟩)

theorem intervals_admissible (F : Cut) (b : Nat) : Admissible (F.intervals b) b F.widths := by
  apply admissible_of_cells
  intro g m
  obtain ⟨z,zm,rfl⟩:=List.mem_map.1 m
  have h:=cell_bounds F b zm
  exact self_uniform (cells_separated F b) m (by omega)

def pieceContacts (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) :=
  F.retainedContacts C xs b (F.intervals b)

def pieceRate (h : Nat) := 3*(Tree.runCoefficient+1)*(2*h+2)+2

theorem piece_contacts_linear (F : Cut) (C : Ceilings) (xs : List Int) (b h : Nat)
    (dim : xs.length=F.fine.size) (ord : F.fine.ordered) (fresh : F.fine.Fresh xs)
    (few : F.high.branchCount≤h) (live : F.high.size>0) :
    F.pieceContacts C xs b ≤ pieceRate h*F.high.size := by
  obtain ⟨D,price⟩:=contacts_lift_high (F.intervals b) F C xs b dim ord fresh (intervals_admissible F b)
  let ys:=tops (F.parts xs)
  have ny : ys.length=F.coarse.size:=by simpa [ys,tops,sizes] using congrArg List.length (parts_spec dim).1
  have nz : (tops (F.owned ys)).length=F.high.size:=by
    simpa [tops,sizes] using (congrArg List.length (owned_spec F ys ny).1).trans (owned_num F)
  have raw:=ForkRecurrence.own_small F.high D _ nz (high_ordered _ (coarse_ordered F ord))
    (high_fresh F ys ny (coarse_fresh F xs dim fresh))
  have port:=ports_le F
  have sat : F.satellite=0:=by cases F <;> simp_all [satellite,high,Tree.size]
  have cap:=(Nat.mul_le_mul_left (Tree.runCoefficient+1) (show 2*F.high.branchCount+2≤2*h+2 by omega))
  have rhs:=Nat.mul_le_mul_right F.high.size cap
  change F.pieceContacts C xs b ≤ 3*F.high.genCost D (tops (F.owned ys)) 0+F.ports at price
  change F.pieceContacts C xs b ≤ (3*(Tree.runCoefficient+1)*(2*h+2)+2)*F.high.size
  rw [Nat.add_mul,Nat.mul_assoc 3, Nat.mul_assoc 3];omega

end DequeSplit.Fringe.Cut
