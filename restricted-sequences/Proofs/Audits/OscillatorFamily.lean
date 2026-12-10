import Audits.CalendarMatrix

/-! The actual family of rectangular binary matrices excluding the
five chronological groups. This establishes the extremal interface directly
from order, including all strip projections and block diagonal replication. -/

namespace DequeOscMatrix
open DequeMatrix

private theorem max_in_segment (p : Nat→Prop) (N : Nat) (inh : ∃n≤N, p n) :
    ∃b≤N, p b ∧ ∀n≤N, p n → n≤b := by
  classical
  induction N with
  | zero =>
    obtain ⟨n,hn,pn⟩ := inh
    have : n=0 := by omega
    subst n; exact ⟨0,by omega,pn,by omega⟩
  | succ N ih =>
    by_cases last : p (N+1)
    · exact ⟨N+1,by omega,last,by omega⟩
    · obtain ⟨n,hn,pn⟩ := inh
      have small : n≤N := by
        by_cases same : n=N+1 <;> simp_all <;> omega
      obtain ⟨b,hb,pb,top⟩ := ih ⟨n,small,pn⟩
      refine ⟨b,by omega,pb,?_⟩
      intro x hx px
      apply top _ _ px
      by_cases same : x=N+1 <;> simp_all <;> omega

private theorem mass_cap (m : Matrix) (r c : Nat) : mass m r c≤r*c := by
  have row (i : Nat) : rowSum m i c≤c := by
    calc rowSum m i c ≤ sum c (fun _=>1) := sum_le_on (by intro j _; cases m i j <;> decide)
         _ = c := by simp [constant_sum]
  exact Nat.le_trans (sum_le_on (fun i _ => row i)) (Nat.le_of_eq (constant_sum r c))

private theorem maximizer (k r c : Nat) :
    ∃ m : Matrix, Avoids k m r c ∧ ∀a : Matrix, Avoids k a r c → mass a r c≤mass m r c := by
  let p := fun n => ∃m : Matrix, Avoids k m r c ∧ mass m r c=n
  let z : Matrix := fun _ _ => false
  have can : Avoids k z r c := by intro g; have hit := g.guard.hit; contradiction
  obtain ⟨b,_,⟨m,good,eq⟩,best⟩ := max_in_segment p (r*c)
    ⟨mass z r c,mass_cap z r c,⟨z,can,rfl⟩⟩
  refine ⟨m,good,?_⟩
  intro a ok; rw [eq]; exact best _ (mass_cap a _ _) ⟨a,ok,rfl⟩

noncomputable def largestMatrix (k r c : Nat) : Matrix := Classical.choose (maximizer k r c)

theorem largest_avoids (k r c : Nat) : Avoids k (largestMatrix k r c) r c :=
  (Classical.choose_spec (maximizer k r c)).1

noncomputable def extremalMass (k r c : Nat) : Nat := mass (largestMatrix k r c) r c

theorem extremal_upper (k r c : Nat) (a : Matrix) (h : Avoids k a r c) :
    mass a r c≤extremalMass k r c := (Classical.choose_spec (maximizer k r c)).2 a h

private theorem occupied {n : Nat} {f : Nat→Bool} (h : 0<sum n (fun i => if f i then 1 else 0)) :
    ∃i<n, f i=true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases last : f n=true
    · exact ⟨n,by omega,last⟩
    · have h' : 0<sum n (fun i=>if f i then 1 else 0) := by simpa [sum,last] using h
      obtain ⟨i,hi,ok⟩ := ih h'; exact ⟨i,by omega,ok⟩

private theorem block_lt {t i j a b : Nat} (lt : i<j) (ha : a<t) :
    t*i+a<t*j+b := by
  have h := Nat.mul_le_mul_left t lt
  change t*(i+1)≤t*j at h; rw [Nat.mul_succ] at h; omega

private theorem within {t i r a : Nat} (hi : i<r) (ha : a<t) : t*i+a<t*r := by
  simpa using (block_lt (b:=0) hi ha)

theorem avoids_rowsOR {k t r c : Nat} {m : Matrix} (h : Avoids k m (t*r) c) :
    Avoids k (rowOR m t) r c := by
  classical
  have exists_offset (x : Mark (rowOR m t) r c) : ∃a<t, m (t*x.row+a) x.col=true :=
    occupied (of_decide_eq_true x.hit)
  let off := fun x => Classical.choose (exists_offset x)
  have has := fun x => Classical.choose_spec (exists_offset x)
  let f : Mark (rowOR m t) r c→Mark m (t*r) c := fun x =>
    ⟨t*x.row+off x,x.col,within x.rowBound (has x).1,x.colBound,(has x).2⟩
  exact reflects h f (fun a _ lt => block_lt lt (has a).1) (fun _ _ lt=>lt)

theorem avoids_colsOR {k t r c : Nat} {m : Matrix} (h : Avoids k m r (t*c)) :
    Avoids k (colOR m t) r c := by
  classical
  have exists_offset (x : Mark (colOR m t) r c) : ∃a<t, m x.row (t*x.col+a)=true :=
    occupied (of_decide_eq_true x.hit)
  let off := fun x => Classical.choose (exists_offset x)
  have has := fun x => Classical.choose_spec (exists_offset x)
  let f : Mark (colOR m t) r c→Mark m r (t*c) := fun x =>
    ⟨x.row,t*x.col+off x,x.rowBound,within x.colBound (has x).1,(has x).2⟩
  exact reflects h f (fun _ _ lt=>lt) (fun a _ lt=>block_lt lt (has a).1)

private def index (xs : List Nat) (i : Nat) := xs[i]?.getD 0

private theorem index_at (xs : List Nat) (i : Nat) (h : i<xs.length) : index xs i=xs[i] := by
  simp [index,List.getElem?_eq_getElem h]

private theorem index_order {xs : List Nat} {c i j : Nat}
    (sub : xs.Sublist (List.range c)) (hi : i<xs.length) (hj : j<xs.length) (lt : i<j) :
    index xs i<index xs j := by
  rw [index_at _ _ hi,index_at _ _ hj]
  exact (List.pairwise_lt_range.sublist sub).rel_getElem_of_lt hi hj lt

private theorem index_bound {xs : List Nat} {c i : Nat}
    (sub : xs.Sublist (List.range c)) (hi : i<xs.length) : index xs i<c := by
  rw [index_at _ _ hi]
  exact List.mem_range.mp (sub.subset (List.getElem_mem hi))

private theorem index_sum (xs : List Nat) (f : Nat→Nat) :
    sum xs.length (fun j => f (index xs j))=(xs.map f).sum := by
  rw [←range_sum]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have lt : j<xs.length := by simpa using h2
    simp [index_at _ _ lt]

theorem row_restriction {k t r c : Nat} {m : Matrix} (h : Avoids k m (t*r) c)
    (i : Nat) (hi : i<r) (js : List Nat) (sub : js.Sublist (List.range c)) :
    (js.map (stripHeight m t i)).sum ≤ extremalMass k t js.length := by
  let a : Matrix := fun b j => m (t*i+b) (index js j)
  let f : Mark a t js.length→Mark m (t*r) c := fun z =>
    ⟨t*i+z.row,index js z.col,within hi z.rowBound,index_bound sub z.colBound,z.hit⟩
  have ok := reflects h f (fun _ _ lt=>Nat.add_lt_add_left lt _) (fun x y ord=>index_order sub x.colBound y.colBound ord)
  have eq : mass a t js.length=(js.map (stripHeight m t i)).sum := by
    unfold mass rowSum
    rw [transpose_sum]
    exact index_sum js (stripHeight m t i)
  exact eq ▸ extremal_upper k _ _ _ ok

theorem col_restriction {k t r c : Nat} {m : Matrix} (h : Avoids k m r (t*c))
    (j : Nat) (hj : j<c) (rs : List Nat) (sub : rs.Sublist (List.range r)) :
    (rs.map (stripHeight (transpose m) t j)).sum ≤ extremalMass k rs.length t := by
  let a : Matrix := fun i b => m (index rs i) (t*j+b)
  let f : Mark a rs.length t→Mark m r (t*c) := fun z =>
    ⟨index rs z.row,t*j+z.col,index_bound sub z.rowBound,within hj z.colBound,z.hit⟩
  have ok := reflects h f (fun x y ord=>index_order sub x.rowBound y.rowBound ord) (fun _ _ lt=>Nat.add_lt_add_left lt _)
  have eq : mass a rs.length t=(rs.map (stripHeight (transpose m) t j)).sum := index_sum rs (stripHeight (transpose m) t j)
  exact eq ▸ extremal_upper k _ _ _ ok

private def localPattern {α β : Type} {r c : α→Nat} {r' c' : β→Nat} (g : Pattern r c)
    (p : α→Prop) (f : α→β) (pg : p g.guard) (pc : p g.center) (pa : p g.afterCenter)
    (ps : ∀s∈g.pairs, p s.1 ∧ p s.2)
    (row : ∀x y, p x → p y → r x<r y → r' (f x)<r' (f y))
    (col : ∀x y, p x → p y → c x<c y → c' (f x)<c' (f y)) : Pattern r' c' where
  guard := f g.guard
  center := f g.center
  afterCenter := f g.afterCenter
  pairs := g.pairs.map (fun s => (f s.1,f s.2))
  first := row _ _ pg pc g.first
  centerRows := row _ _ pc pa g.centerRows
  capColumns := ⟨col _ _ pc pa g.capColumns.1,col _ _ pa pg g.capColumns.2⟩
  sideRows := by
    intro s hs; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨a,b,c⟩ := g.sideRows t ht
    obtain ⟨p1,p2⟩ := ps t ht
    exact ⟨row _ _ pg p1 a,row _ _ p1 pc b,row _ _ pa p2 c⟩
  sideColumns := by
    intro s hs; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨a,b⟩ := g.sideColumns t ht; obtain ⟨p1,p2⟩ := ps t ht
    exact ⟨col _ _ p1 p2 a,col _ _ p2 pc b⟩
  separated := by
    apply List.pairwise_map.mpr
    exact g.separated.imp_of_mem (fun h₁ h₂ lt => col _ _ (ps _ h₁).2 (ps _ h₂).1 lt)

def diagonal (m : Matrix) (r c : Nat) : Matrix :=
  fun i j => decide (i/r=j/c) && m (i%r) (j%c)

private theorem mod_order {x y t : Nat} (same : x/t=y/t) (lt : x<y) : x%t<y%t := by
  have a := Nat.div_add_mod x t; have b := Nat.div_add_mod y t; rw [same] at a; omega

theorem avoids_diagonal {k t r c : Nat} {m : Matrix} (h : Avoids k m r c) :
    Avoids k (diagonal m r c) (t*r) (t*c) := by
  intro G size
  have hr : 0<r := by
    have := G.guard.rowBound; by_cases z : r=0 <;> simp_all <;> omega
  have hc : 0<c := by
    have := G.guard.colBound; by_cases z : c=0 <;> simp_all <;> omega
  let M := Mark (diagonal m r c) (t*r) (t*c)
  have eq (z : M) : z.row/r=z.col/c := of_decide_eq_true (Bool.and_eq_true_iff.mp z.hit).1
  let p := fun z : M => z.row/r=G.guard.row/r
  have inside (z : M) (lower : G.guard.row≤z.row) (upper : z.col≤G.guard.col) : p z := by
    have lhs := Nat.div_le_div_right (c:=r) lower
    have rhs := Nat.div_le_div_right (c:=c) upper
    rw [←eq z,←eq G.guard] at rhs
    exact Nat.le_antisymm rhs lhs
  let raw : M→Mark m r c := fun z =>
    ⟨z.row%r,z.col%c,Nat.mod_lt _ hr,Nat.mod_lt _ hc,(Bool.and_eq_true_iff.mp z.hit).2⟩
  have gr := G.first; have gc := G.centerRows; obtain ⟨ce,ag⟩ := G.capColumns
  let smaller := localPattern (r':=fun x=>x.row) (c':=fun x=>x.col) G p raw rfl (inside _ (by omega) (by omega)) (inside _ (by omega) (by omega))
    (by
      intro s hs; obtain ⟨l,a,b⟩ := G.sideRows s hs; obtain ⟨lc,ac⟩ := G.sideColumns s hs
      exact ⟨inside _ (by omega) (by omega),inside _ (by omega) (by omega)⟩)
    (by
      intro x y px py lt
      apply mod_order _ lt
      exact Eq.trans px py.symm)
    (by
      intro x y px py lt
      apply mod_order _ lt
      rw [←eq x,←eq y]
      exact Eq.trans px py.symm)
  apply h smaller
  simpa [smaller,localPattern] using size

private theorem single_sum (n i value : Nat) (hi : i<n) :
    sum n (fun j => if i=j then value else 0)=value := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases same : i=n
    · subst i
      have misses : sum n (fun j=>if n=j then value else 0)=sum n (fun _=>0) :=
        sum_eq_on (by intro j hj; simp [show n≠j by omega])
      simp [sum,misses,constant_sum]
    · have lt : i<n := by omega
      simpa [sum,same] using ih lt

private theorem div_index {d i a : Nat} (ha : a<d) : (d*i+a)/d=i := by
  rw [Nat.mul_add_div (by omega : 0<d),Nat.div_eq_of_lt ha,Nat.add_zero]

private theorem mod_index {d i a : Nat} (ha : a<d) : (d*i+a)%d=a := by
  simp [Nat.mul_comm d i,Nat.mod_eq_of_lt ha]

theorem diagonal_mass (m : Matrix) (t r c : Nat) :
    mass (diagonal m r c) (t*r) (t*c)=t*mass m r c := by
  have segment (i a j : Nat) (ha : a<r) :
      sum c (fun b=>if diagonal m r c (r*i+a) (c*j+b) then 1 else 0) =
        if i=j then rowSum m a c else 0 := by
    by_cases same : i=j
    · simp only [same,ite_true]
      exact sum_eq_on (by intro b hb; simp [diagonal,div_index ha,div_index hb,mod_index ha,mod_index hb])
    · simp only [same,ite_false]
      calc _=sum c (fun _=>0) := sum_eq_on (by
             intro b hb; simp [diagonal,div_index ha,div_index hb,same])
           _=0 := by simp [constant_sum]
  have fullRow (i a : Nat) (hi : i<t) (ha : a<r) :
      rowSum (diagonal m r c) (r*i+a) (t*c)=rowSum m a c := by
    unfold rowSum
    rw [Nat.mul_comm t c,block_sum]
    rw [sum_eq_on (fun j _=>segment i a j ha)]
    exact single_sum _ _ _ hi
  unfold mass
  rw [Nat.mul_comm t r,block_sum]
  calc _=sum t (fun _=>sum r (fun a=>rowSum m a c)) := sum_eq_on (by
            intro i hi; exact sum_eq_on (fun a ha=>fullRow i a hi ha))
       _=_ := constant_sum _ _

noncomputable def family (k : Nat) : DequeMatrix.Extremal where
  allowed := fun r c m=>Avoids k m r c
  ext := extremalMass k
  upper := extremal_upper k
  blowup := by
    intro r c t
    let a := largestMatrix k r c
    exact ⟨diagonal a r c,avoids_diagonal (Classical.choose_spec (maximizer k r c)).1,
      Nat.le_of_eq (diagonal_mass a t r c).symm⟩
  rowsOR := fun _ _ _ _ h => avoids_rowsOR h
  colsOR := fun _ _ _ _ h => avoids_colsOR h
  rowSub := fun _ _ _ _ h => row_restriction h
  colSub := fun _ _ _ _ h => col_restriction h

/-- An avoidance predicate that is preserved whenever every marked entry
can be lifted in both strict orders. These two generic closure properties
generate the finite extremal family needed by the rectangular bootstrap. -/
structure OrderedRule where
  allows : Matrix → Nat → Nat → Prop
  zero : ∀r c,allows (fun _ _=>false) r c
  pull : ∀{m a r c s t},allows m r c →
    ∀f : Mark a s t→Mark m r c,
      (∀x y,x.row<y.row→(f x).row<(f y).row) →
      (∀x y,x.col<y.col→(f x).col<(f y).col) → allows a s t
  copies : ∀{m r c}, allows m r c→∀t,allows (diagonal m r c) (t*r) (t*c)

namespace OrderedRule
variable (A : OrderedRule)

private theorem witness (r c : Nat) :
    ∃ m : Matrix,A.allows m r c ∧ ∀a : Matrix,A.allows a r c→mass a r c≤mass m r c := by
  let p := fun n=>∃m : Matrix,A.allows m r c ∧ mass m r c=n
  let z : Matrix := fun _ _=>false
  obtain ⟨b,_,⟨m,good,eq⟩,best⟩ := max_in_segment p (r*c)
    ⟨mass z r c,mass_cap z r c,⟨z,A.zero r c,rfl⟩⟩
  exact ⟨m,good,fun a ok=>eq ▸ best _ (mass_cap a _ _) ⟨a,ok,rfl⟩⟩

noncomputable def largest (r c : Nat) : Matrix := Classical.choose (A.witness r c)

theorem valid (r c : Nat) : A.allows (A.largest r c) r c :=
  (Classical.choose_spec (A.witness r c)).1

noncomputable def limit (r c : Nat) := mass (A.largest r c) r c

theorem bound (r c : Nat) (a : Matrix) (h : A.allows a r c) :
    mass a r c≤A.limit r c := (Classical.choose_spec (A.witness r c)).2 a h
theorem avoids_rowsOR {t r c : Nat} {m : Matrix} (h : A.allows m (t*r) c) :
    A.allows (rowOR m t) r c := by
  classical
  have exists_offset (x : Mark (rowOR m t) r c) : ∃a<t, m (t*x.row+a) x.col=true :=
    occupied (of_decide_eq_true x.hit)
  let off := fun x => Classical.choose (exists_offset x)
  have has := fun x => Classical.choose_spec (exists_offset x)
  let f : Mark (rowOR m t) r c→Mark m (t*r) c := fun x =>
    ⟨t*x.row+off x,x.col,within x.rowBound (has x).1,x.colBound,(has x).2⟩
  exact A.pull h f (fun a _ lt => block_lt lt (has a).1) (fun _ _ lt=>lt)

theorem avoids_colsOR {t r c : Nat} {m : Matrix} (h : A.allows m r (t*c)) :
    A.allows (colOR m t) r c := by
  classical
  have exists_offset (x : Mark (colOR m t) r c) : ∃a<t, m x.row (t*x.col+a)=true :=
    occupied (of_decide_eq_true x.hit)
  let off := fun x => Classical.choose (exists_offset x)
  have has := fun x => Classical.choose_spec (exists_offset x)
  let f : Mark (colOR m t) r c→Mark m r (t*c) := fun x =>
    ⟨x.row,t*x.col+off x,x.rowBound,within x.colBound (has x).1,(has x).2⟩
  exact A.pull h f (fun _ _ lt=>lt) (fun a _ lt=>block_lt lt (has a).1)

theorem row_restriction {t r c : Nat} {m : Matrix} (h : A.allows m (t*r) c)
    (i : Nat) (hi : i<r) (js : List Nat) (sub : js.Sublist (List.range c)) :
    (js.map (stripHeight m t i)).sum ≤ A.limit t js.length := by
  let a : Matrix := fun b j => m (t*i+b) (index js j)
  let f : Mark a t js.length→Mark m (t*r) c := fun z =>
    ⟨t*i+z.row,index js z.col,within hi z.rowBound,index_bound sub z.colBound,z.hit⟩
  have ok := A.pull h f (fun _ _ lt=>Nat.add_lt_add_left lt _) (fun x y ord=>index_order sub x.colBound y.colBound ord)
  have eq : mass a t js.length=(js.map (stripHeight m t i)).sum := by
    unfold mass rowSum
    rw [transpose_sum]
    exact index_sum js (stripHeight m t i)
  exact eq ▸ A.bound _ _ _ ok

theorem col_restriction {t r c : Nat} {m : Matrix} (h : A.allows m r (t*c))
    (j : Nat) (hj : j<c) (rs : List Nat) (sub : rs.Sublist (List.range r)) :
    (rs.map (stripHeight (transpose m) t j)).sum ≤ A.limit rs.length t := by
  let a : Matrix := fun i b => m (index rs i) (t*j+b)
  let f : Mark a rs.length t→Mark m r (t*c) := fun z =>
    ⟨index rs z.row,t*j+z.col,index_bound sub z.rowBound,within hj z.colBound,z.hit⟩
  have ok := A.pull h f (fun x y ord=>index_order sub x.rowBound y.rowBound ord) (fun _ _ lt=>Nat.add_lt_add_left lt _)
  have eq : mass a rs.length t=(rs.map (stripHeight (transpose m) t j)).sum := index_sum rs (stripHeight (transpose m) t j)
  exact eq ▸ A.bound _ _ _ ok


noncomputable def extremal : DequeMatrix.Extremal where
  allowed := fun r c m=>A.allows m r c
  ext := A.limit
  upper := A.bound
  blowup := by
    intro r c t
    exact ⟨diagonal (A.largest r c) r c,A.copies (A.valid r c) t,
      Nat.le_of_eq (diagonal_mass (A.largest r c) t r c).symm⟩
  rowsOR := fun _ _ _ _ h=>A.avoids_rowsOR h
  colsOR := fun _ _ _ _ h=>A.avoids_colsOR h
  rowSub := fun _ _ _ _ h=>A.row_restriction h
  colSub := fun _ _ _ _ h=>A.col_restriction h

end OrderedRule

end DequeOscMatrix

namespace DequeCalendar.History
open DequeMatrix DequeOscMatrix

/-- The literal contact bound from finite rectangle estimates. The proof
constructs the matrix family and requires no closure, replication, or
large-dimension sparsity hypothesis. The constant D allows the fixed small
values of the arity parameter. -/
theorem single_bin_from_finite (s : History) (cal : DequeOscillator.Calendar)
    (K H g D h : Nat) (phys : s.Realization cal K) (gpos : 0<g) (square : g*g≤D*(K+1))
    (finiteRows : ∀ n≤sampleSize H (K+1), ∀ m, Avoids (K+1) m (stripSize H (K+1) g) n →
      mass m (stripSize H (K+1) g) n ≤ H*((K+1)*stripSize H (K+1) g+g*n))
    (finiteCols : ∀ n≤sampleSize H g, ∀ m, Avoids (K+1) m n (stripSize H (K+1) g) →
      mass m n (stripSize H (K+1) g) ≤ H*((K+1)*n+g*stripSize H (K+1) g))
    (pieces : s.blockCount≤3*h) (active : (K+1)*h≤3*s.far.length) :
    s.marks.length≤2*s.rows.length+(3+9*(4*H*(1+(2*H+1)*D)))*s.far.length := by
  apply s.single_bin_from_oscillator cal K (4*H*(1+(2*H+1)*D)) h phys _ pieces active
  intro n m ok
  let k := K+1
  let F := family k
  have fr (c : Nat) (hc : c≤sampleSize H k) :=
    finiteRows c hc _ (Classical.choose_spec (maximizer k (stripSize H k g) c)).1
  have fc (r : Nat) (hr : r≤sampleSize H g) :=
    finiteCols r hr _ (Classical.choose_spec (maximizer k r (stripSize H k g))).1
  have rect := extremal_bootstrap F H k g (by dsimp [k]; omega) gpos fr fc n n
  have raw := Nat.le_trans (extremal_upper k n n m ok) rect
  have fee := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (2*H+1) square)
  have weaken := Nat.mul_le_mul_left (4*H) (Nat.add_le_add_left fee (k*n))
  apply Nat.le_trans raw
  apply Nat.le_trans weaken
  exact Nat.le_of_eq (by
    change 4*H*(k*n+(2*H+1)*(D*k)*n)=4*H*(1+(2*H+1)*D)*(k*n)
    have expand : (1+(2*H+1)*D)*(k*n) = k*n+(2*H+1)*(D*k)*n := by
      rw [Nat.add_mul 1,Nat.one_mul]
      ac_rfl
    exact Eq.trans (congrArg (fun z => 4*H*z) expand.symm) (Nat.mul_assoc _ _ _).symm)

end DequeCalendar.History
