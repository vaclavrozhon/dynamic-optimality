import Audits.GridTelescope

/-! Each physical sponsor has three separate chronological delivery runs.
The rows of this table count those runs separately. The columns retain
their true physical identities. Scores at a row use its sponsor's height. -/
namespace DequeRuns
open DequeGrid
open DequeGrid.Grid (rank_le capped_fee times_sum any_le_sum count_yes optionUnit end_charge level_count logHeight)

structure Table where
  n : Nat
  row : Nat→List Nat
  col : Nat→List Nat
  rowsOrdered : ∀a<3*n,(row a).Pairwise (·<·)
  colsOrdered : ∀z<n,(col z).Pairwise (·<·)
  rowBound : ∀a<3*n,∀z∈row a,z<n
  colBound : ∀z<n,∀a∈col z,a<3*n
  incidence : ∀a<3*n,∀z<n,z∈row a↔a∈col z
  uniqueOwner : ∀z<n,∀a∈col z,∀b∈col z,a/3=b/3→a=b
  ordered : ∀a<3*n,∀z∈row a,a/3<z
  aligned : ∀a<3*n,∀z∈row a,∀c e,prev (row a) z=some c→next (row a) z=some e→
    ∃b,next (col z) a=some b ∧ b/3=c

namespace Table

def mass (G : Table) (f : Nat→Nat→Nat) := total (List.range (3*G.n)) (fun a=>total (G.row a) (f a))
def heightSum (G : Table) (f : Nat→Nat) := total (List.range G.n) f
def rawEdges (G : Table) := (List.range (3*G.n)).flatMap (fun a=>(G.row a).map (fun z=>(a,z)))
def nonGrowth (h : Nat→Nat) (a z : Nat) := if h z≤h (a/3) then 1 else 0
def phi (h : Nat→Nat) (a z : Nat) := min (h (a/3)) (h z)
def left (G : Table) (f : Nat→Nat→Nat) (a z : Nat) := value (f a) (prev (G.row a) z)
def down (G : Table) (f : Nat→Nat→Nat) (a z : Nat) := value (fun b=>f b z) (next (G.col z) a)
def plus (G : Table) (h : Nat→Nat) (a z : Nat) := G.down (phi h) a z-G.left (phi h) a z
def minus (G : Table) (h : Nat→Nat) (a z : Nat) := G.left (phi h) a z-G.down (phi h) a z
def rawSize (G : Table) := G.mass (fun _ _=>1)

@[simp] theorem raw_mem {G : Table} {a z : Nat} : (a,z)∈G.rawEdges ↔ a<3*G.n ∧ z∈G.row a := by
  simp [rawEdges]

theorem mass_eq (G : Table) (f g : Nat→Nat→Nat) (h : ∀a<3*G.n,∀z∈G.row a,f a z=g a z) :
    G.mass f=G.mass g := eq_sum _ _ _ (fun a ha=>eq_sum _ _ _ (h a (List.mem_range.mp ha)))

theorem mass_le (G : Table) (f g : Nat→Nat→Nat) (h : ∀a<3*G.n,∀z∈G.row a,f a z≤g a z) :
    G.mass f≤G.mass g := le_sum _ _ _ (fun a ha=>le_sum _ _ _ (h a (List.mem_range.mp ha)))

theorem mass_add (G : Table) (f g : Nat→Nat→Nat) :
    G.mass (fun a z=>f a z+g a z)=G.mass f+G.mass g := by
  unfold mass
  rw [eq_sum _ _ _ (fun a _=>add_sum (G.row a) (f a) (g a)),add_sum]

theorem slot_sum (n : Nat) (f : Nat→Nat) :
    total (List.range (3*n)) (fun a=>f (a/3))=3*total (List.range n) f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega]
    simp only [total,List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at *
    have a : (3*n+2)/3=n := by omega
    have b : (3*n+1)/3=n := by omega
    have c : (3*n)/3=n := by omega
    rw [a,b,c,ih]
    omega
private theorem dual (G : Table) (f : Nat→Nat→Nat) :
    G.mass f=total (List.range G.n) (fun z=>total (G.col z) (fun p=>f p z)) := by
  unfold mass
  have row (p : Nat) (hp : p∈List.range (3*G.n)) :
      total (G.row p) (f p)=total (List.range G.n) (fun z=>if z∈G.row p then f p z else 0) :=
    mask_sum ((G.rowsOrdered p (List.mem_range.mp hp)).imp Nat.ne_of_lt) List.nodup_range
      (fun v hv=>List.mem_range.mpr (G.rowBound p (List.mem_range.mp hp) v hv)) _
  rw [eq_sum _ _ _ row,swap_sum]
  apply eq_sum; intro z hz
  have col : total (G.col z) (fun p=>f p z)=total (List.range (3*G.n)) (fun p=>if p∈G.col z then f p z else 0) :=
    mask_sum ((G.colsOrdered z (List.mem_range.mp hz)).imp Nat.ne_of_lt) List.nodup_range
      (fun p hp=>List.mem_range.mpr (G.colBound z (List.mem_range.mp hz) p hp)) _
  rw [col]; apply eq_sum; intro p hp
  simp only [G.incidence p (List.mem_range.mp hp) z (List.mem_range.mp hz)]

private theorem left_budget (G : Table) (f : Nat→Nat→Nat) :
    G.mass (G.left f)+total (List.range (3*G.n)) (fun p=>value (f p) (G.row p).reverse.head?)=G.mass f := by
  unfold mass left
  rw [←add_sum]
  exact eq_sum _ _ _ (fun p hp=>reverse_sum _ (G.rowsOrdered p (List.mem_range.mp hp)) (f p))

private theorem down_budget (G : Table) (f : Nat→Nat→Nat) : G.mass (G.down f)≤G.mass f := by
  rw [G.dual,G.dual]
  apply le_sum; intro z hz
  have tel := forward_sum _ (G.colsOrdered z (List.mem_range.mp hz)) (fun p=>f p z)
  unfold down; omega

private theorem row_ends (G : Table) :
    G.mass (fun p z=>optionUnit (prev (G.row p) z)+optionUnit (next (G.row p) z))≤6*G.n := by
  unfold mass
  calc _≤total (List.range (3*G.n)) (fun _=>2) := le_sum _ _ _ (by
         intro p hp; rw [add_sum]
         have forward := end_charge (G.row p) _ _ (forward_sum _ (G.rowsOrdered _ (List.mem_range.mp hp)) (fun _=>1))
         have backward := end_charge (G.row p) _ _ (reverse_sum _ (G.rowsOrdered _ (List.mem_range.mp hp)) (fun _=>1))
         omega)
       _=_ := by simp [const_sum]; omega

theorem telescope (G : Table) (h : Nat→Nat) :
    G.mass (G.plus h)≤G.mass (G.minus h)+3*G.heightSum h := by
  have balance := G.mass_eq
    (fun p z=>G.left (phi h) p z+G.plus h p z)
    (fun p z=>G.down (phi h) p z+G.minus h p z) (by
      intro p _ z _; unfold plus minus; omega)
  rw [G.mass_add,G.mass_add] at balance
  have fwd := G.down_budget (phi h)
  have back := G.left_budget (phi h)
  have fee : total (List.range (3*G.n)) (fun p=>value (phi h p) (G.row p).reverse.head?)≤3*G.heightSum h := by
    unfold heightSum
    rw [←slot_sum]
    apply le_sum; intro p _
    cases (G.row p).reverse.head? with
    | none => exact Nat.zero_le _
    | some z => exact Nat.min_le_left _ _
  omega

theorem count_sites (G : Table) (h : Nat→Nat) :
    G.rawSize≤6*G.n+2*G.mass (nonGrowth h)+G.mass (G.plus h) := by
  have sites := G.mass_le (fun _ _=>1)
    (fun p z=> (optionUnit (prev (G.row p) z)+optionUnit (next (G.row p) z))+
      G.left (nonGrowth h) p z+G.down (nonGrowth h) p z+G.plus h p z) (by
      intro p hp z hz
      cases old : prev (G.row p) z with
      | none => simp [optionUnit]; omega
      | some c =>
        cases future : next (G.row p) z with
        | none => simp [optionUnit]; omega
        | some e =>
          obtain ⟨b,mid,hb⟩ := G.aligned p hp z hz c e old future
          simp only [plus,left,down,old,mid,value,Option.map_some,Option.getD_some,optionUnit,
            Option.isNone_some,Bool.false_eq_true,ite_false,Nat.zero_add]
          unfold nonGrowth phi
          rw [hb]
          by_cases a : h c≤h (p/3) <;> by_cases d : h z≤h c <;> simp [a,d] <;> omega)
  rw [G.mass_add,G.mass_add,G.mass_add] at sites
  have rows := G.left_budget (nonGrowth h)
  have cols := G.down_budget (nonGrowth h)
  have ends := G.row_ends
  change G.mass (fun _ _=>1)≤_
  omega

/-- A high sponsor and row predecessor with a strictly low target. -/

def lowTurn (G : Table) (h : Nat→Nat) (t p z : Nat) :=
  match prev (G.row p) z, next (G.row p) z with
  | some c,some _=>if h z<t ∧ t≤h (p/3) ∧ t≤h c then 1 else 0
  | _,_=>0

private theorem sum_levels (G : Table) (h : Nat→Nat) (cap : Nat) :
    G.mass (fun p z=>total (List.range cap) (fun i=>G.lowTurn h (i+1) p z))=
      total (List.range cap) (fun i=>G.mass (G.lowTurn h (i+1))) := by
  unfold mass
  rw [eq_sum _ _ _ (fun p _=>swap_sum (G.row p) _ (fun z i=>G.lowTurn h (i+1) p z)),swap_sum]

private theorem last_height (G : Table) (h : Nat→Nat) :
    G.mass (fun p z=>if (next (G.row p) z).isNone then h (p/3) else 0)≤3*G.heightSum h := by
  unfold mass heightSum
  rw [←slot_sum]
  apply le_sum; intro p hp
  have n := end_charge (G.row p) _ _ (forward_sum _ (G.rowsOrdered _ (List.mem_range.mp hp)) (fun _=>1))
  have scaled (xs : List Nat) (f : Nat→Nat) (u : Nat) :
      total xs (fun z=>u*f z)=u*total xs f := by
    induction xs <;> simp_all [total,Nat.mul_add]
  calc _=total (G.row p) (fun z=>h (p/3)*optionUnit (next (G.row p) z)) := eq_sum _ _ _ (by
         intro z _; cases val : next (G.row p) z <;> simp [optionUnit,val])
       _=h (p/3)*total (G.row p) (fun z=>optionUnit (next (G.row p) z)) := scaled _ _ _
       _≤h (p/3)*1 := Nat.mul_le_mul_left _ n
       _=_ := by simp

/-- Interior negative scores count exactly the intervening rank levels. -/

theorem negative_turns (G : Table) (h : Nat→Nat) (cap : Nat) (bounded : ∀p<G.n,h p≤cap) :
    G.mass (G.minus h)≤3*G.heightSum h+total (List.range cap) (fun i=>G.mass (G.lowTurn h (i+1))) := by
  have localPay := G.mass_le (G.minus h)
    (fun p z=>(if (next (G.row p) z).isNone then h (p/3) else 0)+
      total (List.range cap) (fun i=>G.lowTurn h (i+1) p z)) (by
    intro p hp z hz
    cases old : prev (G.row p) z with
    | none => simp [minus,left,old,value]
    | some c =>
      cases later : next (G.row p) z with
      | none =>
        simp only [minus,left,old,value,Option.map_some,Option.getD_some,Option.isNone_none,ite_true]
        unfold phi; omega
      | some e =>
        obtain ⟨b,mid,hb⟩ := G.aligned p hp z hz c e old later
        have boundedP := bounded (p/3) (by omega)
        have eq := eq_sum (List.range cap) (fun i=>G.lowTurn h (i+1) p z)
          (fun i=>if h z<i+1 ∧ i+1≤min (h (p/3)) (h c) then 1 else 0) (by
          intro i _; simp [lowTurn,old,later,Nat.le_min])
        simp only [minus,left,down,old,mid,value,Option.map_some,Option.getD_some,
          Option.isNone_some,Bool.false_eq_true,ite_false,Nat.zero_add,eq,level_count,phi,hb]
        omega)
  rw [G.mass_add,G.sum_levels] at localPay
  exact Nat.le_trans localPay (Nat.add_le_add_right (G.last_height h) _)

/-- The raw table estimate before inserting the physical sparse
high/low calendar receipts. All quantities count the actual ordered
incidences and no face multiplicities need to be assumed. -/
theorem grid_bound (G : Table) (h : Nat→Nat) (cap : Nat) (bounded : ∀p<G.n,h p≤cap) :
    G.rawSize≤6*G.n+2*G.mass (nonGrowth h)+6*G.heightSum h+
      total (List.range cap) (fun i=>G.mass (G.lowTurn h (i+1))) := by
  have sites := G.count_sites h
  have tel := G.telescope h
  have neg := G.negative_turns h cap bounded
  omega


theorem raw_nodup (G : Table) : G.rawEdges.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p hp
    apply List.pairwise_map.mpr
    apply (G.rowsOrdered p (List.mem_range.mp hp)).imp
    intro x y lt eq
    have := congrArg Prod.snd eq
    change x=y at this; omega
  · apply List.nodup_range.imp
    intro x y ne a ha b hb eq
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst eq)


private theorem edge_total (G : Table) (f : Nat→Nat→Nat) :
    (G.rawEdges.map (fun q=>f q.1 q.2)).sum=G.mass f := by
  unfold rawEdges mass
  generalize List.range (3*G.n)=ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa [total,List.map_append,List.map_map,Function.comp_def,List.sum_append] using ih


theorem filter_mass (G : Table) (test : Nat→Nat→Bool) :
    (G.rawEdges.filter (fun q=>test q.1 q.2)).length=G.mass (fun p z=>if test p z then 1 else 0) := by
  rw [count_yes,←G.edge_total]

theorem size_edges (G : Table) : G.rawSize=G.rawEdges.length := by
  have same := G.filter_mass (fun _ _=>true)
  have all : G.rawEdges.filter (fun _=>true)=G.rawEdges := List.filter_eq_self.mpr (by simp)
  simpa only [ite_true,all,rawSize] using same.symm

def interior (G : Table) (p z : Nat) :=
  (prev (G.row p) z).isSome && (next (G.row p) z).isSome

theorem interior_iff {G : Table} {p z : Nat} :
    G.interior p z ↔ ∃c e, prev (G.row p) z=some c ∧ next (G.row p) z=some e := by
  simp [interior,Option.isSome_iff_exists]

theorem interior_loss (G : Table) (test : Nat→Nat→Bool) :
    G.mass (fun p z=>if test p z then 1 else 0)≤6*G.n+
      (G.rawEdges.filter (fun e=>G.interior e.1 e.2 && test e.1 e.2)).length := by
  rw [G.filter_mass (fun p z=>G.interior p z && test p z)]
  have bits := G.mass_le (fun p z=>if test p z then 1 else 0)
    (fun p z=>optionUnit (prev (G.row p) z)+optionUnit (next (G.row p) z)+
      (if G.interior p z && test p z then 1 else 0)) (by
        intro p _ z _
        cases a : prev (G.row p) z <;> cases b : next (G.row p) z <;> cases t : test p z <;>
          simp [interior,optionUnit,a,b])
  rw [G.mass_add] at bits
  exact Nat.le_trans bits (Nat.add_le_add_right G.row_ends _)


def turnSites (G : Table) (h : Nat→Nat) (t : Nat) :=
  G.rawEdges.filter (fun q=>decide (G.lowTurn h t q.1 q.2=1))

theorem turn_mem {G : Table} {h : Nat→Nat} {t p z : Nat} :
    (p,z)∈G.turnSites h t ↔ p<3*G.n ∧ z∈G.row p ∧ ∃c e,
      prev (G.row p) z=some c ∧ next (G.row p) z=some e ∧ h z<t ∧ t≤h (p/3) ∧ t≤h c := by
  unfold turnSites
  rw [List.mem_filter,raw_mem]
  cases a : prev (G.row p) z <;> cases b : next (G.row p) z <;> simp [lowTurn,a,b,and_assoc]

theorem turn_nodup (G : Table) (h : Nat→Nat) (t : Nat) : (G.turnSites h t).Nodup :=
  List.filter_sublist.nodup G.raw_nodup

theorem turn_count (G : Table) (h : Nat→Nat) (t : Nat) :
    (G.turnSites h t).length=G.mass (G.lowTurn h t) := by
  unfold turnSites
  rw [count_yes,←G.edge_total]
  congr 1; apply List.map_congr_left
  intro s _
  cases l : prev (G.row s.1) s.2 <;> cases r : next (G.row s.1) s.2 <;>
    simp [lowTurn,l,r] <;> split <;> simp_all

def highKeys (G : Table) (h : Nat→Nat) (t : Nat) := (List.range G.n).filter (fun x=>decide (t≤h x))

@[simp] theorem high_mem {G : Table} {h : Nat→Nat} {t x : Nat} :
    x∈G.highKeys h t ↔ x<G.n ∧ t≤h x := by simp [highKeys]


private theorem high_cost (G : Table) (F : Nat→Nat) (cap : Nat) :
    total (List.range cap) (fun i=>(2^(i+1)+1)*(G.highKeys (logHeight F) (i+1)).length) ≤
      3*G.heightSum F := by
  have row (t : Nat) :
      (2^t+1)*(G.highKeys (logHeight F) t).length =
        total (List.range G.n) (fun p=>if t≤logHeight F p then 2^t+1 else 0) := by
    unfold highKeys
    rw [count_yes]
    change (2^t+1)*total (List.range G.n) (fun x=>if decide (t≤logHeight F x) then 1 else 0)=_
    rw [←times_sum]
    apply eq_sum; intro p _; by_cases yes : t≤logHeight F p <;> simp [yes]
  rw [eq_sum _ _ _ (fun i _=>row (i+1)),swap_sum]
  calc _≤total (List.range G.n) (fun p=>3*F p) :=
          le_sum _ _ _ (fun p _=>capped_fee cap F p)
       _=_ := times_sum _ _ _


theorem linear_from_receipts (G : Table) (F : Nat→Nat) (C : Nat)
    (slab : ∀t,0<t→(G.turnSites (logHeight F) t).length≤C*(2^t+1)*(G.highKeys (logHeight F) t).length) :
    G.rawSize≤6*G.n+2*G.mass (nonGrowth (logHeight F))+(6+3*C)*G.heightSum F := by
  let h := logHeight F
  let cap := G.heightSum F
  have bound (p : Nat) (hp : p<G.n) : h p≤cap :=
    Nat.le_trans (rank_le F p) (any_le_sum (List.range G.n) F (List.mem_range.mpr hp))
  have price := G.grid_bound h cap bound
  have totalTurns := le_sum (List.range cap) (fun i=>G.mass (G.lowTurn h (i+1)))
    (fun i=>C*((2^(i+1)+1)*(G.highKeys h (i+1)).length)) (by
    intro i _
    rw [←G.turn_count,←Nat.mul_assoc]; exact slab (i+1) (by omega))
  rw [times_sum] at totalTurns
  have fee := Nat.le_trans totalTurns (Nat.mul_le_mul_left C (G.high_cost F cap))
  have ranks : G.heightSum h≤G.heightSum F := le_sum _ _ _ (fun p _=>rank_le F p)
  rw [Nat.add_mul]
  have collect : C*(3*G.heightSum F)=3*C*G.heightSum F := by ac_rfl
  rw [collect] at fee
  change G.rawSize≤6*G.n+2*G.mass (nonGrowth h)+(6*G.heightSum F+3*C*G.heightSum F)
  omega


end Table
end DequeRuns
