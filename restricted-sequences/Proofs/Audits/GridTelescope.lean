import Audits.OscillatorFinite

/-! The two-way telescope on the raw, spatially ordered physical adjacency
graph. Right and left gaps in an actual finite list have zero weight.
Successive-neighbor equality at an interior entry is deduced directly from
the two strict ordered graph rules. -/
namespace DequeGrid

def total (xs : List Nat) (f : Nat→Nat) := (xs.map f).sum

theorem eq_sum (xs : List Nat) (f g : Nat→Nat) (h : ∀x∈xs,f x=g x) :
    total xs f=total xs g := by simp [total,List.map_congr_left h]

theorem le_sum (xs : List Nat) (f g : Nat→Nat) (h : ∀x∈xs,f x≤g x) :
    total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)))

theorem add_sum (xs : List Nat) (f g : Nat→Nat) :
    total xs (fun x=>f x+g x)=total xs f+total xs g := by
  induction xs <;> simp_all [total] <;> omega

theorem const_sum (xs : List Nat) (v : Nat) : total xs (fun _=>v)=v*xs.length := by
  induction xs <;> simp_all [total,Nat.mul_succ] <;> omega

theorem swap_sum (xs ys : List Nat) (f : Nat→Nat→Nat) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => simpa [total] using (const_sum ys 0).symm
  | cons x xs ih =>
    change total ys (f x)+total xs (fun x=>total ys (f x))=total ys (fun y=>f x y+total xs (fun x=>f x y))
    rw [ih,add_sum]

private theorem single_sum (xs : List Nat) (nd : xs.Nodup) (i fee : Nat) :
    total xs (fun u=>if u=i then fee else 0) = if i∈xs then fee else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    change (if x=i then fee else 0)+total xs (fun u=>if u=i then fee else 0)=_
    rw [ih tail]; by_cases e : x=i <;> simp_all [eq_comm]

theorem mask_sum {xs ys : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) (incl : xs⊆ys) (f : Nat→Nat) :
    total xs f=total ys (fun y=>if y∈xs then f y else 0) := by
  calc _=total xs (fun x=>total ys (fun y=>if y=x then f x else 0)) := eq_sum _ _ _ (by
         intro x hx; simp [single_sum ys ny x (f x),incl hx])
       _=total ys (fun y=>total xs (fun x=>if y=x then f x else 0)) := swap_sum _ _ _
       _=_ := eq_sum _ _ _ (by
         intro y _
         have eq := eq_sum xs (fun x=>if y=x then f x else 0) (fun x=>if x=y then f y else 0) (by
           intro x _; by_cases same : x=y <;> simp_all [eq_comm])
         rw [eq,single_sum _ nx])

def value (f : Nat→Nat) (x : Option Nat) := (x.map f).getD 0

private def neighbor (lt : Nat→Nat→Prop) [DecidableRel lt] (xs : List Nat) (x : Nat) := xs.find? (fun y=>decide (lt x y))

private theorem finds_head (lt : Nat→Nat→Prop) [DecidableRel lt] (xs : List Nat) (x : Nat)
    (all : ∀y∈xs,lt x y) : neighbor lt xs x=xs.head? := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [neighbor,List.find?,all y List.mem_cons_self]

/-- Every entry but the first is the successor of exactly one preceding
entry, including when the row is empty. -/
private theorem list_telescope (lt : Nat→Nat→Prop) [DecidableRel lt]
    (irr : ∀x,¬lt x x) (asym : ∀x y,lt x y→¬lt y x) (xs : List Nat) (ord : xs.Pairwise lt) (f : Nat→Nat) :
    total xs (fun x=>value f (neighbor lt xs x))+value f xs.head?=total xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have left : neighbor lt (a::xs) a=xs.head? := by
      simpa [neighbor,List.find?,irr a] using finds_head lt xs a first
    have same := eq_sum xs (fun x=>value f (neighbor lt (a::xs) x)) (fun x=>value f (neighbor lt xs x)) (by
      intro x hx; simp [neighbor,List.find?,asym a x (first x hx)])
    change value f (neighbor lt (a::xs) a)+total xs (fun x=>value f (neighbor lt (a::xs) x))+f a=f a+total xs f
    rw [left,same]
    have prior := ih tail
    omega

private theorem found_mem {lt : Nat→Nat→Prop} [DecidableRel lt] {xs : List Nat} {a b : Nat}
    (yes : neighbor lt xs a=some b) : b∈xs ∧ lt a b := by
  exact ⟨List.mem_of_find?_eq_some yes,of_decide_eq_true (List.find?_some (p:=fun y=>decide (lt a y)) yes)⟩

private theorem least (lt : Nat→Nat→Prop) [DecidableRel lt] (irr : ∀x,¬lt x x)
    (asym : ∀x y,lt x y→¬lt y x)
    {xs : List Nat} (ord : xs.Pairwise lt) {a b c : Nat} (out : neighbor lt xs a=some b)
    (mem : c∈xs) (ordAC : lt a c) : ¬lt c b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases chosen : lt a x
    · have eq : x=b := by simpa [neighbor,List.find?,chosen] using out
      subst b
      rcases List.mem_cons.mp mem with same | h
      · subst c; exact irr _
      · exact asym _ _ (first c h)
    · have remain : neighbor lt xs a=some b := by simpa [neighbor,List.find?,chosen] using out
      rcases List.mem_cons.mp mem with eq | h
      · subst c; contradiction
      · exact ih tail remain h

private theorem none_later {lt : Nat→Nat→Prop} [DecidableRel lt] {xs : List Nat} {a : Nat}
    (out : neighbor lt xs a=none) {b : Nat} (mem : b∈xs) : ¬lt a b := by
  intro yes
  have h := List.find?_eq_none.mp out b mem
  simp [yes] at h

def next (xs : List Nat) (v : Nat) := neighbor (·<·) xs v
def prev (xs : List Nat) (v : Nat) := neighbor (·>·) xs.reverse v

theorem next_mem {xs : List Nat} {a b : Nat} (hit : next xs a=some b) : b∈xs ∧ a<b := found_mem hit

theorem prev_mem {xs : List Nat} {a b : Nat} (hit : prev xs a=some b) : b∈xs ∧ b<a :=
  ⟨List.mem_reverse.mp (found_mem hit).1,(found_mem hit).2⟩

theorem prev_gap {xs : List Nat} (ord : xs.Pairwise (·<·)) {z c q : Nat}
    (old : prev xs z=some c) (mem : q∈xs) (cq : c<q) : ¬q<z := by
  intro qz
  exact least (·>·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) (List.pairwise_reverse.mpr ord)
    old (List.mem_reverse.mpr mem) qz cq

theorem next_gap {xs : List Nat} (ord : xs.Pairwise (·<·)) {c z q : Nat}
    (go : next xs c=some z) (mem : q∈xs) (cq : c<q) : ¬q<z :=
  least (·<·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) ord go mem cq

theorem prev_next {xs : List Nat} (ord : xs.Pairwise (·<·)) {z c : Nat}
    (known : z∈xs) (old : prev xs z=some c) : next xs c=some z := by
  obtain ⟨_,cz⟩ := prev_mem old
  cases n : next xs c with
  | none => exact False.elim (none_later n known cz)
  | some b =>
    obtain ⟨hb,cb⟩ := next_mem n
    have noMore := least (·<·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) ord n known cz
    have noLess : ¬b<z := by
      intro bz; exact least (·>·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) (List.pairwise_reverse.mpr ord)
        old (List.mem_reverse.mpr hb) bz cb
    have eq : b=z := by omega
    simp [eq]

theorem next_prev {xs : List Nat} (ord : xs.Pairwise (·<·)) {p c : Nat}
    (known : p∈xs) (n : next xs p=some c) : prev xs c=some p := by
  obtain ⟨_,pc⟩ := next_mem n
  cases old : prev xs c with
  | none => exact False.elim (none_later old (List.mem_reverse.mpr known) pc)
  | some b =>
    obtain ⟨hb,bc⟩ := prev_mem old
    have noLess := least (·>·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) (List.pairwise_reverse.mpr ord)
      old (List.mem_reverse.mpr known) pc
    have noMore : ¬p<b := by
      intro pb; exact least (·<·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) ord n hb pb bc
    have eq : b=p := by omega
    simp [eq]

private theorem rev_sum (xs : List Nat) (f : Nat→Nat) : total xs.reverse f=total xs f := by
  simp [total,List.map_reverse]

theorem forward_sum (xs : List Nat) (ord : xs.Pairwise (·<·)) (f : Nat→Nat) :
    total xs (fun a=>value f (next xs a))+value f xs.head?=total xs f :=
  list_telescope _ Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) xs ord f

theorem reverse_sum (xs : List Nat) (ord : xs.Pairwise (·<·)) (f : Nat→Nat) :
    total xs (fun a=>value f (prev xs a))+value f xs.reverse.head?=total xs f := by
  have law := list_telescope (·>·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) xs.reverse
    (List.pairwise_reverse.mpr ord) f
  simpa only [rev_sum,prev] using law

/-- A finite raw adjacency table with its actual two axis orders, the
strict four-coordinate fan exclusion, and exact consecutive row linkage. -/
structure Grid where
  n : Nat
  row : Nat→List Nat
  col : Nat→List Nat
  rowsOrdered : ∀p<n,(row p).Pairwise (·<·)
  colsOrdered : ∀z<n,(col z).Pairwise (·<·)
  rowBound : ∀p<n,∀z∈row p,z<n
  colBound : ∀z<n,∀p∈col z,p<n
  incidence : ∀p<n,∀z<n,z∈row p↔p∈col z
  increasing : ∀p<n,∀z∈row p,p<z
  exclusion : ∀p b c z e, p<b→b<c→c<z→z<e→c∈row p→e∈row p→z∈row b→False
  linkage : ∀p<n,∀ c∈row p,∀ z∈row p,c<z→(∀q∈row p,c<q→¬q<z)→z∈row c

def rowOf (n : Nat) (hit : Nat→Nat→Bool) (p : Nat) := (List.range n).filter (hit p)
def colOf (n : Nat) (hit : Nat→Nat→Bool) (z : Nat) := (List.range n).filter (fun p=>hit p z)

def fromRelation (n : Nat) (hit : Nat→Nat→Bool)
    (ordered : ∀p<n,∀z<n,hit p z→p<z)
    (excluded : ∀p b c z e, p<b→b<c→c<z→z<e→e<n→hit p c→hit p e→hit b z→False)
    (linked : ∀p<n,∀c z,c<z→z<n→hit p c→hit p z→
      (∀q,c<q→q<z→¬hit p q)→hit c z) : Grid where
  n := n
  row := rowOf n hit
  col := colOf n hit
  rowsOrdered := fun _ _=>List.Pairwise.filter _ List.pairwise_lt_range
  colsOrdered := fun _ _=>List.Pairwise.filter _ List.pairwise_lt_range
  rowBound := fun _ _ _ hz=>List.mem_range.mp (List.mem_filter.mp hz).1
  colBound := fun _ _ _ hp=>List.mem_range.mp (List.mem_filter.mp hp).1
  incidence := fun p hp z hz=>by simp [rowOf,colOf,hp,hz]
  increasing := fun p hp z hz=>ordered p hp z (List.mem_range.mp (List.mem_filter.mp hz).1) (List.mem_filter.mp hz).2
  exclusion := fun p b c z e pb bc cz ze pc pe bz=>
    excluded p b c z e pb bc cz ze (List.mem_range.mp (List.mem_filter.mp pe).1)
      (List.mem_filter.mp pc).2 (List.mem_filter.mp pe).2 (List.mem_filter.mp bz).2
  linkage := by
    intro p hp c hc z hz cz gap
    obtain ⟨zr,pz⟩ := List.mem_filter.mp hz
    have zn := List.mem_range.mp zr
    exact List.mem_filter.mpr ⟨zr,linked p hp c z cz zn (List.mem_filter.mp hc).2 pz (by
      intro q cq qz edge
      exact gap q (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),edge⟩) cq qz)⟩

namespace Grid

def mass (G : Grid) (w : Nat→Nat→Nat) := total (List.range G.n) (fun p=>total (G.row p) (w p))

private theorem mass_eq (G : Grid) (f g : Nat→Nat→Nat) (h : ∀p<G.n,∀z∈G.row p,f p z=g p z) :
    G.mass f=G.mass g := eq_sum _ _ _ (fun p hp=>eq_sum _ _ _ (h p (List.mem_range.mp hp)))

private theorem mass_le (G : Grid) (f g : Nat→Nat→Nat) (h : ∀p<G.n,∀z∈G.row p,f p z≤g p z) :
    G.mass f≤G.mass g := le_sum _ _ _ (fun p hp=>le_sum _ _ _ (h p (List.mem_range.mp hp)))

private theorem mass_add (G : Grid) (f g : Nat→Nat→Nat) :
    G.mass (fun p z=>f p z+g p z)=G.mass f+G.mass g := by
  unfold mass
  rw [eq_sum _ _ _ (fun p _=>add_sum (G.row p) (f p) (g p)),add_sum]

private theorem dual (G : Grid) (f : Nat→Nat→Nat) :
    G.mass f=total (List.range G.n) (fun z=>total (G.col z) (fun p=>f p z)) := by
  unfold mass
  have row (p : Nat) (hp : p∈List.range G.n) :
      total (G.row p) (f p)=total (List.range G.n) (fun z=>if z∈G.row p then f p z else 0) :=
    mask_sum ((G.rowsOrdered p (List.mem_range.mp hp)).imp Nat.ne_of_lt) List.nodup_range
      (fun v hv=>List.mem_range.mpr (G.rowBound p (List.mem_range.mp hp) v hv)) _
  rw [eq_sum _ _ _ row,swap_sum]
  apply eq_sum; intro z hz
  have col : total (G.col z) (fun p=>f p z)=total (List.range G.n) (fun p=>if p∈G.col z then f p z else 0) :=
    mask_sum ((G.colsOrdered z (List.mem_range.mp hz)).imp Nat.ne_of_lt) List.nodup_range
      (fun p hp=>List.mem_range.mpr (G.colBound z (List.mem_range.mp hz) p hp)) _
  rw [col]; apply eq_sum; intro p hp
  simp only [G.incidence p (List.mem_range.mp hp) z (List.mem_range.mp hz)]

/-- In an interior site, its left neighbor in the row is precisely the
following sponsor in the column. The last row entry is deliberately excluded. -/
theorem interior_neighbor (G : Grid) {p z c e : Nat} (hp : p<G.n) (hz : z∈G.row p)
    (old : prev (G.row p) z=some c) (future : next (G.row p) z=some e) :
    next (G.col z) p=some c := by
  obtain ⟨rc,cz⟩ := found_mem old
  have hc : c∈G.row p := List.mem_reverse.mp rc
  obtain ⟨he,ze⟩ := found_mem future
  have pc := G.increasing p hp c hc
  have csize := G.rowBound p hp c hc
  have zsize := G.rowBound p hp z hz
  have noBetween (q : Nat) (hq : q∈G.row p) (cq : c<q) : ¬q<z := by
    intro qz
    exact least (·>·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) (List.pairwise_reverse.mpr (G.rowsOrdered p hp))
      old (List.mem_reverse.mpr hq) qz cq
  have link := G.linkage p hp c hc z hz cz noBetween
  have here := (G.incidence c csize z zsize).1 link
  cases eq : next (G.col z) p with
  | none => exact False.elim (none_later eq here pc)
  | some b =>
    obtain ⟨bz,pb⟩ := found_mem eq
    have atmost : ¬c<b := least (·<·) Nat.lt_irrefl (fun _ _=>Nat.lt_asymm) (G.colsOrdered z zsize) eq here pc
    have bsize := G.colBound z zsize b bz
    by_cases same : b=c
    · simp [same]
    · exact False.elim (G.exclusion p b c z e pb (by omega) cz ze hc he ((G.incidence b bsize z zsize).2 bz))


def left (G : Grid) (f : Nat→Nat→Nat) (p z : Nat) := value (f p) (prev (G.row p) z)

def down (G : Grid) (f : Nat→Nat→Nat) (p z : Nat) := value (fun c=>f c z) (next (G.col z) p)

private theorem left_budget (G : Grid) (f : Nat→Nat→Nat) :
    G.mass (G.left f)+total (List.range G.n) (fun p=>value (f p) (G.row p).reverse.head?)=G.mass f := by
  unfold mass left
  rw [←add_sum]
  exact eq_sum _ _ _ (fun p hp=>reverse_sum _ (G.rowsOrdered p (List.mem_range.mp hp)) (f p))

private theorem down_budget (G : Grid) (f : Nat→Nat→Nat) : G.mass (G.down f)≤G.mass f := by
  rw [G.dual,G.dual]
  apply le_sum; intro z hz
  have tel := forward_sum _ (G.colsOrdered z (List.mem_range.mp hz)) (fun p=>f p z)
  unfold down; omega

def optionUnit (x : Option Nat) := if x.isNone then 1 else 0

theorem end_charge (xs : List Nat) (go : Nat→Option Nat) (endKey : Option Nat)
    (law : total xs (fun a=>value (fun _=>1) (go a))+value (fun _=>1) endKey=total xs (fun _=>1)) :
    total xs (fun a=>optionUnit (go a))≤1 := by
  have one := eq_sum xs (fun a=>value (fun _=>1) (go a)+optionUnit (go a)) (fun _=>1) (by
    intro u _; cases go u <;> rfl)
  rw [add_sum] at one
  have fee : value (fun _=>1) endKey≤1 := by cases endKey <;> simp [value]
  omega

private theorem row_ends (G : Grid) :
    G.mass (fun p z=>optionUnit (prev (G.row p) z)+optionUnit (next (G.row p) z))≤2*G.n := by
  unfold mass
  calc _≤total (List.range G.n) (fun _=>2) := le_sum _ _ _ (by
         intro p hp; rw [add_sum]
         have forward := end_charge (G.row p) _ _ (forward_sum _ (G.rowsOrdered _ (List.mem_range.mp hp)) (fun _=>1))
         have backward := end_charge (G.row p) _ _ (reverse_sum _ (G.rowsOrdered _ (List.mem_range.mp hp)) (fun _=>1))
         omega)
       _=_ := by simp [const_sum]

def phi (h : Nat→Nat) (p z : Nat) := min (h p) (h z)

def plus (G : Grid) (h : Nat→Nat) (p z : Nat) := G.down (phi h) p z-G.left (phi h) p z
def minus (G : Grid) (h : Nat→Nat) (p z : Nat) := G.left (phi h) p z-G.down (phi h) p z

def heightSum (G : Grid) (h : Nat→Nat) := total (List.range G.n) h

/-- Total positive score is paid by total negative score and one height
per raw row, regardless of how many sites are omitted at grid ends. -/
theorem telescope (G : Grid) (h : Nat→Nat) :
    G.mass (G.plus h)≤G.mass (G.minus h)+G.heightSum h := by
  have balance := G.mass_eq
    (fun p z=>G.left (phi h) p z+G.plus h p z)
    (fun p z=>G.down (phi h) p z+G.minus h p z) (by
      intro p _ z _; unfold plus minus; omega)
  rw [G.mass_add,G.mass_add] at balance
  have fwd := G.down_budget (phi h)
  have back := G.left_budget (phi h)
  have fee : total (List.range G.n) (fun p=>value (phi h p) (G.row p).reverse.head?)≤G.heightSum h := by
    apply le_sum; intro p _
    cases (G.row p).reverse.head? with
    | none => exact Nat.zero_le _
    | some z => exact Nat.min_le_left _ _
  omega

def nonGrowth (h : Nat→Nat) (p z : Nat) := if h z≤h p then 1 else 0

def rawSize (G : Grid) := G.mass (fun _ _=>1)

/-- A site with both real row neighbors and two strictly increasing
supports contributes at least one unit to the positive score. Each
nonincreasing support occurrence is charged at most twice. -/
theorem count_sites (G : Grid) (h : Nat→Nat) :
    G.rawSize≤2*G.n+2*G.mass (nonGrowth h)+G.mass (G.plus h) := by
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
          have mid := G.interior_neighbor hp hz old future
          simp only [plus,left,down,old,mid,value,Option.map_some,Option.getD_some,optionUnit,
            Option.isNone_some,Bool.false_eq_true,ite_false,Nat.zero_add]
          unfold nonGrowth phi
          by_cases a : h c≤h p <;> by_cases b : h z≤h c <;> simp [a,b] <;> omega)
  rw [G.mass_add,G.mass_add,G.mass_add] at sites
  have rows := G.left_budget (nonGrowth h)
  have cols := G.down_budget (nonGrowth h)
  have ends := G.row_ends
  change G.mass (fun _ _=>1)≤_
  omega

/-- An interior raw incidence with high source and preceding target and a
strictly low current target. The threshold is a positive integer height. -/
def lowTurn (G : Grid) (h : Nat→Nat) (t p z : Nat) :=
  match prev (G.row p) z, next (G.row p) z with
  | some c,some _=>if h z<t ∧ t≤h p ∧ t≤h c then 1 else 0
  | _,_=>0

theorem level_count (cap lo hi : Nat) :
    total (List.range cap) (fun i=>if lo<i+1 ∧ i+1≤hi then 1 else 0)=min cap hi-lo := by
  induction cap with
  | zero => simp [total]
  | succ cap ih =>
    simp only [total,List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at *
    rw [ih]
    split <;> omega

private theorem sum_levels (G : Grid) (h : Nat→Nat) (cap : Nat) :
    G.mass (fun p z=>total (List.range cap) (fun i=>G.lowTurn h (i+1) p z))=
      total (List.range cap) (fun i=>G.mass (G.lowTurn h (i+1))) := by
  unfold mass
  rw [eq_sum _ _ _ (fun p _=>swap_sum (G.row p) _ (fun z i=>G.lowTurn h (i+1) p z)),swap_sum]

private theorem last_height (G : Grid) (h : Nat→Nat) :
    G.mass (fun p z=>if (next (G.row p) z).isNone then h p else 0)≤G.heightSum h := by
  unfold mass heightSum
  apply le_sum; intro p hp
  have n := end_charge (G.row p) _ _ (forward_sum _ (G.rowsOrdered _ (List.mem_range.mp hp)) (fun _=>1))
  have scaled (xs : List Nat) (f : Nat→Nat) (u : Nat) :
      total xs (fun z=>u*f z)=u*total xs f := by
    induction xs <;> simp_all [total,Nat.mul_add]
  calc _=total (G.row p) (fun z=>h p*optionUnit (next (G.row p) z)) := eq_sum _ _ _ (by
         intro z _; cases val : next (G.row p) z <;> simp [optionUnit,val])
       _=h p*total (G.row p) (fun z=>optionUnit (next (G.row p) z)) := scaled _ _ _
       _≤h p*1 := Nat.mul_le_mul_left _ n
       _=_ := by simp

/-- Negative scores at interior sites equal the number of levels where
their two sponsors are high and the target is low. Last row entries
have total possible negative cost at most one source height per row. -/
theorem negative_turns (G : Grid) (h : Nat→Nat) (cap : Nat) (bounded : ∀p<G.n,h p≤cap) :
    G.mass (G.minus h)≤G.heightSum h+total (List.range cap) (fun i=>G.mass (G.lowTurn h (i+1))) := by
  have localPay := G.mass_le (G.minus h)
    (fun p z=>(if (next (G.row p) z).isNone then h p else 0)+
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
        have mid := G.interior_neighbor hp hz old later
        have boundedP := bounded p hp
        have eq := eq_sum (List.range cap) (fun i=>G.lowTurn h (i+1) p z)
          (fun i=>if h z<i+1 ∧ i+1≤min (h p) (h c) then 1 else 0) (by
          intro i _; simp [lowTurn,old,later,Nat.le_min])
        simp only [minus,left,down,old,mid,value,Option.map_some,Option.getD_some,
          Option.isNone_some,Bool.false_eq_true,ite_false,Nat.zero_add,eq,level_count,phi]
        omega)
  rw [G.mass_add,G.sum_levels] at localPay
  exact Nat.le_trans localPay (Nat.add_le_add_right (G.last_height h) _)

/-- The raw table estimate before inserting the physical sparse
high/low calendar receipts. All quantities count the actual ordered
incidences and no face multiplicities need to be assumed. -/
theorem grid_bound (G : Grid) (h : Nat→Nat) (cap : Nat) (bounded : ∀p<G.n,h p≤cap) :
    G.rawSize≤2*G.n+2*G.mass (nonGrowth h)+2*G.heightSum h+
      total (List.range cap) (fun i=>G.mass (G.lowTurn h (i+1))) := by
  have sites := G.count_sites h
  have tel := G.telescope h
  have neg := G.negative_turns h cap bounded
  omega


def rawEdges (G : Grid) := (List.range G.n).flatMap (fun p=>(G.row p).map (fun z=>(p,z)))

@[simp] theorem raw_mem {G : Grid} {p z : Nat} : (p,z)∈G.rawEdges ↔ p<G.n ∧ z∈G.row p := by
  simp [rawEdges]

theorem raw_nodup (G : Grid) : G.rawEdges.Nodup := by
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

private theorem edge_total (G : Grid) (f : Nat→Nat→Nat) :
    (G.rawEdges.map (fun q=>f q.1 q.2)).sum=G.mass f := by
  unfold rawEdges mass
  generalize List.range G.n=ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa [total,List.map_append,List.map_map,Function.comp_def,List.sum_append] using ih

theorem count_yes (xs : List α) (p : α→Bool) :
    (xs.filter p).length=(xs.map (fun x=>if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [List.filter,h,ih] <;> omega

theorem filter_mass (G : Grid) (test : Nat→Nat→Bool) :
    (G.rawEdges.filter (fun q=>test q.1 q.2)).length=G.mass (fun p z=>if test p z then 1 else 0) := by
  rw [count_yes,←G.edge_total]

theorem size_edges (G : Grid) : G.rawSize=G.rawEdges.length := by
  have same := G.filter_mass (fun _ _=>true)
  have all : G.rawEdges.filter (fun _=>true)=G.rawEdges := List.filter_eq_self.mpr (by simp)
  simpa only [ite_true,all,rawSize] using same.symm

def interior (G : Grid) (p z : Nat) :=
  (prev (G.row p) z).isSome && (next (G.row p) z).isSome

theorem interior_iff {G : Grid} {p z : Nat} :
    G.interior p z ↔ ∃c e, prev (G.row p) z=some c ∧ next (G.row p) z=some e := by
  simp [interior,Option.isSome_iff_exists]

theorem interior_loss (G : Grid) (test : Nat→Nat→Bool) :
    G.mass (fun p z=>if test p z then 1 else 0)≤2*G.n+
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

def turnSites (G : Grid) (h : Nat→Nat) (t : Nat) :=
  G.rawEdges.filter (fun q=>decide (G.lowTurn h t q.1 q.2=1))

theorem turn_mem {G : Grid} {h : Nat→Nat} {t p z : Nat} :
    (p,z)∈G.turnSites h t ↔ p<G.n ∧ z∈G.row p ∧ ∃c e,
      prev (G.row p) z=some c ∧ next (G.row p) z=some e ∧ h z<t ∧ t≤h p ∧ t≤h c := by
  unfold turnSites
  rw [List.mem_filter,raw_mem]
  cases a : prev (G.row p) z <;> cases b : next (G.row p) z <;> simp [lowTurn,a,b,and_assoc]

theorem turn_nodup (G : Grid) (h : Nat→Nat) (t : Nat) : (G.turnSites h t).Nodup :=
  List.filter_sublist.nodup G.raw_nodup

theorem turn_count (G : Grid) (h : Nat→Nat) (t : Nat) :
    (G.turnSites h t).length=G.mass (G.lowTurn h t) := by
  unfold turnSites
  rw [count_yes,←G.edge_total]
  congr 1; apply List.map_congr_left
  intro s _
  cases l : prev (G.row s.1) s.2 <;> cases r : next (G.row s.1) s.2 <;>
    simp [lowTurn,l,r] <;> split <;> simp_all

def highKeys (G : Grid) (h : Nat→Nat) (t : Nat) := (List.range G.n).filter (fun x=>decide (t≤h x))

@[simp] theorem high_mem {G : Grid} {h : Nat→Nat} {t x : Nat} :
    x∈G.highKeys h t ↔ x<G.n ∧ t≤h x := by simp [highKeys]

def logHeight (F : Nat→Nat) (p : Nat) := (1+F p).log2

theorem less_activity {F : Nat→Nat} {z t : Nat} (h : logHeight F z<t) : F z<2^t := by
  have deeper := (Nat.log2_lt (by omega : 1+F z≠0)).1 h; omega

theorem rank_le (F : Nat→Nat) (p : Nat) : logHeight F p≤F p := by
  have lt (h : Nat) : h<2^h := by
    induction h with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  have l := lt (logHeight F p)
  have b := Nat.log2_self_le (by omega : 1+F p≠0)
  change 2^(logHeight F p)≤1+F p at b; omega

private theorem geometric (h : Nat) :
    total (List.range h) (fun i=>2^(i+1)+1)+2=2*(2^h)+h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [total,List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at *
    rw [Nat.pow_succ]; omega

private theorem capped (cap h : Nat) :
    total (List.range cap) (fun i=>if i+1≤h then 2^(i+1)+1 else 0) =
      total (List.range (min cap h)) (fun i=>2^(i+1)+1) := by
  induction cap with
  | zero => simp [total]
  | succ n ih =>
    by_cases inH : n+1≤h
    · rw [Nat.min_eq_left inH]
      have old : min n h=n := Nat.min_eq_left (by omega)
      rw [old] at ih
      simp [total,List.range_succ,List.sum_append,inH] at *; exact ih
    · have old : min n h=h := Nat.min_eq_right (by omega)
      have more : min (n+1) h=h := Nat.min_eq_right (by omega)
      rw [old] at ih; rw [more]
      simp [total,List.range_succ,List.sum_append,inH] at *; exact ih

theorem capped_fee (cap : Nat) (F : Nat→Nat) (p : Nat) :
    total (List.range cap) (fun i=>if i+1≤logHeight F p then 2^(i+1)+1 else 0)≤3*F p := by
  rw [capped]
  have base := geometric (min cap (logHeight F p))
  have hc := Nat.min_le_right cap (logHeight F p)
  have h2 := Nat.pow_le_pow_right (by decide : 0<2) hc
  have b := Nat.log2_self_le (by omega : 1+F p≠0)
  change 2^(logHeight F p)≤1+F p at b
  have small := rank_le F p
  omega

theorem times_sum (rows : List Nat) (v : Nat) (f : Nat→Nat) :
    total rows (fun p=>v*f p)=v*total rows f := by
  induction rows <;> simp_all [total,Nat.mul_add]

private theorem high_cost (G : Grid) (F : Nat→Nat) (cap : Nat) :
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

theorem any_le_sum (xs : List Nat) (w : Nat→Nat) {p : Nat} (mem : p∈xs) : w p≤total xs w := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change w p≤w x+total xs w
    rcases List.mem_cons.mp mem with e | tail
    · subst p; omega
    · have := ih tail; omega

/-- Dyadic sparse-receipt conclusion: a per-level price of at most C
times (2^t+1) times the number of high keys sums to at most 3C total FAR
contacts. This theorem uses no ordinal bound or large-activity cutoff. -/
theorem linear_from_receipts (G : Grid) (F : Nat→Nat) (C : Nat)
    (slab : ∀t,0<t→(G.turnSites (logHeight F) t).length≤C*(2^t+1)*(G.highKeys (logHeight F) t).length) :
    G.rawSize≤2*G.n+2*G.mass (nonGrowth (logHeight F))+(2+3*C)*G.heightSum F := by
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
  change G.rawSize≤2*G.n+2*G.mass (nonGrowth h)+(2*G.heightSum F+3*C*G.heightSum F)
  omega

end Grid
end DequeGrid
