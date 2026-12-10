import Std

/-! Finite-to-uniform bootstrap for the relaxed oscillator matrix theorem.
The local hypothesis bounds only selected columns of one finite row strip
(or selected rows of a column strip). Tall or wide supports and both
contraction multiplicities are derived below, with universal constants. -/

namespace DequeMatrix

private theorem mass_min (xs : List Nat) (a : Nat) (all : ∀ x∈xs, a≤x) :
    a*xs.length≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := all x List.mem_cons_self
    have rest := ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
    simp [Nat.mul_succ] at *; omega

private theorem mass_split (xs : List Nat) (a : Nat) :
    xs.sum ≤ a * (xs.filter (fun x => decide (0<x))).length +
      (xs.filter (fun x => decide (a≤x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases positive : 0<x <;> by_cases large : a≤x <;>
      simp only [List.filter,List.sum_cons,List.length_cons,positive,large,decide_true,decide_false,Nat.mul_succ] <;> omega

/-- In a strip whose small ordered submatrices obey `H*(base+unit*width)`,
the heavy columns cost at most `2*H*base`. Every remaining occupied column
contributes at most one threshold as the strip contracts to a single row. -/
theorem strip_cost (heights : List Nat) (H base unit sample threshold : Nat)
    (positive : 0<sample) (balance : unit*sample=base) (large : 2*H*unit<threshold)
    (finite : ∀ (sub : List Nat), sub.Sublist heights → sub.length≤sample → sub.sum≤H*(base+unit*sub.length)) :
    heights.sum ≤ threshold*(heights.filter (fun x => decide (0<x))).length + 2*H*base := by
  let heavy := heights.filter (fun x => decide (threshold≤x))
  have admissible : heavy.Sublist heights := List.filter_sublist
  have small : heavy.length≤sample := by
    by_cases done : heavy.length<sample
    · omega
    · have len : (heavy.take sample).length=sample := by simp [Nat.min_eq_left (by omega : sample≤heavy.length)]
      have low := mass_min (heavy.take sample) threshold (by
        intro x hx; exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2)
      have high := finite (heavy.take sample) ((List.take_sublist _ _).trans admissible) (by omega)
      have strict := Nat.mul_lt_mul_of_pos_right large positive
      rw [len,balance] at high
      rw [len] at low
      have doubled : (2*H*unit)*sample = H*(base+base) := by
        rw [Nat.mul_assoc, balance,Nat.mul_add,Nat.two_mul,Nat.add_mul]
      omega
  have total := finite heavy admissible small
  have unitBound := Nat.mul_le_mul_left unit small
  rw [balance] at unitBound
  have fees := Nat.mul_le_mul_left H (Nat.add_le_add_left unitBound base)
  have same : H*(base+base)=2*H*base := by rw [Nat.mul_add,Nat.two_mul,Nat.add_mul]
  rw [same] at fees
  have rest := mass_split heights threshold
  change heights.sum ≤ threshold*_+heavy.sum at rest
  omega

abbrev Matrix := Nat → Nat → Bool

/-- Finite sum over 0,...,n-1. -/
def sum : Nat → (Nat→Nat) → Nat
  | 0,_ => 0
  | n+1,f => sum n f+f n

private theorem sum_congr {n : Nat} {f g : Nat→Nat} (eq : ∀ i<n, f i=g i) : sum n f=sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum n f+f n=sum n g+g n
    rw [ih (fun i hi => eq _ (by omega)),eq n (by omega)]

private theorem sum_le {n : Nat} {f g : Nat→Nat} (le : ∀ i<n, f i≤g i) : sum n f≤sum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => le _ (by omega))) (le _ (by omega))

private theorem sum_add (n : Nat) (f g : Nat→Nat) :
    sum n (fun i => f i+g i)=sum n f+sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih]; omega

private theorem sum_zero (n : Nat) : sum n (fun _ => 0)=0 := by
  induction n <;> simp_all [sum]

private theorem sum_const (n a : Nat) : sum n (fun _ => a)=n*a := by
  induction n <;> simp_all [sum,Nat.succ_mul]

private theorem sum_mul (n a : Nat) (f : Nat→Nat) : sum n (fun i => a*f i)=a*sum n f := by
  induction n <;> simp_all [sum,Nat.mul_add]

private theorem sum_swap (r c : Nat) (f : Nat→Nat→Nat) :
    sum r (fun i => sum c (f i)) = sum c (fun j => sum r (fun i => f i j)) := by
  induction r with
  | zero => exact (sum_zero _).symm
  | succ r ih =>
    change sum r (fun i => sum c (f i))+sum c (f r)=sum c (fun j => sum r (fun i => f i j)+f r j)
    rw [ih,sum_add]

private theorem sum_append (r c : Nat) (f : Nat→Nat) :
    sum (r+c) f=sum r f+sum c (fun i => f (r+i)) := by
  induction c with
  | zero => simp [sum]
  | succ c ih => simp [sum,ih,Nat.add_assoc]

private theorem sum_blocks (t r : Nat) (f : Nat→Nat) :
    sum (t*r) f = sum r (fun i => sum t (fun j => f (t*i+j))) := by
  induction r with
  | zero => simp [sum]
  | succ r ih => rw [Nat.mul_succ,sum_append,ih]; rfl

private theorem sum_rangeMap (n : Nat) (f : Nat→Nat) : ((List.range n).map f).sum=sum n f := by
  induction n <;> simp_all [sum,List.range_succ,List.map_append,List.sum_append]

private theorem positives_count (xs : List Nat) :
    (xs.filter (fun x => decide (0<x))).length=(xs.map (fun x => if 0<x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases pos : 0<x <;> simp [pos,ih] <;> omega

def rowSum (m : Matrix) (i c : Nat) := sum c (fun j => if m i j then 1 else 0)

def mass (m : Matrix) (r c : Nat) := sum r (fun i => rowSum m i c)

def transpose (m : Matrix) : Matrix := fun j i => m i j

theorem transpose_mass (m : Matrix) (r c : Nat) : mass m r c=mass (transpose m) c r :=
  sum_swap _ _ _

def stripHeight (m : Matrix) (t i j : Nat) := sum t (fun b => if m (t*i+b) j then 1 else 0)

def rowOR (m : Matrix) (t : Nat) : Matrix := fun i j => decide (0<stripHeight m t i j)

def colOR (m : Matrix) (t : Nat) : Matrix := transpose (rowOR (transpose m) t)

/-- Every actual chosen-column submatrix of these t-row strips is tested
by supplying its increasing sublist of literal column indices. -/
def localRows (m : Matrix) (t r c H base unit sample : Nat) : Prop :=
  ∀ i<r, ∀ (cols : List Nat), cols.Sublist (List.range c) → cols.length≤sample →
    (cols.map (stripHeight m t i)).sum≤H*(base+unit*cols.length)

theorem fold_rows (m : Matrix) (t r c H base unit sample threshold : Nat)
    (pos : 0<sample) (balanced : unit*sample=base) (large : 2*H*unit<threshold)
    (localBound : localRows m t r c H base unit sample) :
    mass m (t*r) c ≤ threshold * mass (rowOR m t) r c + r*(2*H*base) := by
  have strip (i : Nat) (hi : i<r) :
      sum c (stripHeight m t i) ≤ threshold*rowSum (rowOR m t) i c + 2*H*base := by
    let hs := (List.range c).map (stripHeight m t i)
    have cost := strip_cost hs H base unit sample threshold pos balanced large (by
      intro sub h bound
      obtain ⟨cols,hcols,e⟩ := List.sublist_map_iff.mp h
      rw [e] at bound ⊢
      simp only [List.length_map] at bound ⊢
      exact localBound _ hi _ hcols bound)
    rw [positives_count] at cost
    simpa [hs,rowSum,rowOR,List.map_map,Function.comp_def,sum_rangeMap] using cost
  have global := sum_le strip
  unfold mass
  rw [sum_blocks]
  have swap (i : Nat) : sum t (fun b => rowSum m (t*i+b) c)=sum c (stripHeight m t i) :=
    sum_swap t c _
  rw [sum_congr (fun i _ => swap i)]
  simpa only [sum_add,sum_mul,sum_const,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using global

/-- A single blown-up witness suffices: its mass dominates t diagonal copies
of an extremal r-by-c matrix, and contracting both coordinates to r-by-c
bounds the surviving mass by the same extremal value. No vertical or
horizontal sparsity is assumed beyond the finite selected-strip tests. -/
theorem finite_to_uniform (m : Matrix) (r c k g H t a b L R ext : Nat)
    (posA : 0<a*b) (scale : t=2*(a*b))
    (leftSample : 0<L) (leftBalance : g*L=k*t) (leftFee : 2*H*g<a)
    (rightSample : 0<R) (rightBalance : k*R=g*t) (rightFee : 2*H*k<b)
    (leftFinite : localRows m t r (t*c) H (k*t) g L)
    (rightFinite : localRows (transpose (rowOR m t)) t c r H (g*t) k R)
    (copies : t*ext≤mass m (t*r) (t*c))
    (contracted : mass (colOR (rowOR m t) t) r c ≤ ext) :
    ext ≤ 4*H*(k*r+a*g*c) := by
  have rowBound := fold_rows m t r (t*c) H (k*t) g L a leftSample leftBalance leftFee leftFinite
  have colBound := fold_rows (transpose (rowOR m t)) t c r H (g*t) k R b rightSample rightBalance rightFee rightFinite
  rw [←transpose_mass (rowOR m t) r (t*c)] at colBound
  rw [transpose_mass (rowOR (transpose (rowOR m t)) t) c r] at colBound
  change mass (transpose (rowOR (transpose (rowOR m t)) t)) r c ≤ ext at contracted
  have two : mass (rowOR m t) r (t*c) ≤ b*ext+c*(2*H*(g*t)) :=
    Nat.le_trans colBound (Nat.add_le_add_right (Nat.mul_le_mul_left b contracted) _)
  have join := Nat.le_trans (Nat.le_trans copies rowBound)
    (Nat.add_le_add_right (Nat.mul_le_mul_left a two) (r*(2*H*(k*t))))
  let tariff := 2*H*(k*r+a*g*c)
  have collect : a*(b*ext+c*(2*H*(g*t)))+r*(2*H*(k*t)) = (a*b)*ext+t*tariff := by
    simp [tariff,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
      Nat.add_comm,Nat.add_left_comm]
  rw [collect] at join
  have doubled : t*ext=(a*b)*ext+(a*b)*ext := by rw [scale,Nat.two_mul,Nat.add_mul]
  rw [doubled] at join
  have half : (a*b)*ext ≤ t*tariff := by omega
  have reprice : t*tariff=(a*b)*(2*tariff) := by rw [scale]; ac_rfl
  rw [reprice] at half
  have result := Nat.le_of_mul_le_mul_left half posA
  have price : 2*tariff=4*H*(k*r+a*g*c) := by dsimp [tariff]; rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact price ▸ result

def tall (H g : Nat) := (2*H+1)*g

def stripSize (H k g : Nat) := 2*(tall H g*tall H k)

def sampleSize (H units : Nat) := 2*(tall H units*tall H units)

/-- Explicit integral parameters, avoiding all rounding assumptions in the
rectangular bootstrap. Only matrices with one axis t and the other at most
2(2H+1)^2 max(k,g)^2 occur in the supplied witness tests. -/
theorem uniform_parameters (m : Matrix) (r c k g H ext : Nat)
    (kpos : 0<k) (gpos : 0<g)
    (leftFinite : localRows m (stripSize H k g) r ((stripSize H k g)*c) H
        (k*(stripSize H k g)) g (sampleSize H k))
    (rightFinite : localRows (transpose (rowOR m (stripSize H k g))) (stripSize H k g) c r H
        (g*(stripSize H k g)) k (sampleSize H g))
    (copies : stripSize H k g*ext ≤ mass m (stripSize H k g*r) (stripSize H k g*c))
    (contracted : mass (colOR (rowOR m (stripSize H k g)) (stripSize H k g)) r c ≤ ext) :
    ext ≤4*H*(k*r+(2*H+1)*(g*g)*c) := by
  have tp (u : Nat) (hu : 0<u) : 0<tall H u := Nat.mul_pos (by omega) hu
  have sp (u : Nat) (hu : 0<u) : 0<sampleSize H u := Nat.mul_pos (by decide) (Nat.mul_pos (tp _ hu) (tp _ hu))
  have threshold (u : Nat) (hu : 0<u) : 2*H*u<tall H u := by
    unfold tall; rw [Nat.add_mul,Nat.one_mul]; omega
  have leftB : g*sampleSize H k=k*stripSize H k g := by dsimp [sampleSize,stripSize,tall]; ac_rfl
  have rightB : k*sampleSize H g=g*stripSize H k g := by dsimp [sampleSize,stripSize,tall]; ac_rfl
  have result := finite_to_uniform m r c k g H (stripSize H k g) (tall H g) (tall H k)
    (sampleSize H k) (sampleSize H g) ext (Nat.mul_pos (tp _ gpos) (tp _ kpos)) rfl
    (sp _ kpos) leftB (threshold _ gpos) (sp _ gpos) rightB (threshold _ kpos)
    leftFinite rightFinite copies contracted
  simpa only [tall,Nat.mul_assoc] using result

/-- Required closure properties of an extremal matrix family. The two
rectangle projections are precisely deletion down to an ordered subset of
one strip, retaining the original orientation. `blowup` is witnessed by
diagonal copies; it does not presuppose a row or column sparsity estimate. -/
structure Extremal where
  allowed : Nat→Nat→Matrix→Prop
  ext : Nat→Nat→Nat
  upper : ∀ r c m, allowed r c m → mass m r c ≤ ext r c
  blowup : ∀ r c t, ∃ m, allowed (t*r) (t*c) m ∧ t*ext r c≤mass m (t*r) (t*c)
  rowsOR : ∀ t r c m, allowed (t*r) c m → allowed r c (rowOR m t)
  colsOR : ∀ t r c m, allowed r (t*c) m → allowed r c (colOR m t)
  rowSub : ∀ t r c m, allowed (t*r) c m → ∀ i<r, ∀ (js : List Nat),
    js.Sublist (List.range c) → (js.map (stripHeight m t i)).sum ≤ ext t js.length
  colSub : ∀ t r c m, allowed r (t*c) m → ∀ j<c, ∀ (is : List Nat),
    is.Sublist (List.range r) → (is.map (stripHeight (transpose m) t j)).sum ≤ ext is.length t

/-- The finite matrix bound is needed at only two families of dimensions,
t-by-at-most-2(2H+1)^2 k^2 and at-most-2(2H+1)^2 g^2-by-t. Under the standard
matrix closure properties these imply the global rectangular bound. -/
theorem extremal_bootstrap (A : Extremal) (H k g : Nat) (kpos : 0<k) (gpos : 0<g)
    (finiteRows : ∀ n≤sampleSize H k, A.ext (stripSize H k g) n ≤ H*(k*stripSize H k g+g*n))
    (finiteCols : ∀ n≤sampleSize H g, A.ext n (stripSize H k g) ≤ H*(k*n+g*stripSize H k g))
    (r c : Nat) : A.ext r c ≤4*H*(k*r+(2*H+1)*(g*g)*c) := by
  let t := stripSize H k g
  obtain ⟨m,allow,scale⟩ := A.blowup r c t
  have first := A.rowsOR t r (t*c) m allow
  have second := A.colsOR t r c (rowOR m t) first
  apply uniform_parameters m r c k g H (A.ext r c) kpos gpos ?_ ?_ scale (A.upper _ _ _ second)
  · intro i hi cols ok cap
    exact Nat.le_trans (A.rowSub t r (t*c) m allow i hi _ ok) (finiteRows _ cap)
  · intro j hj rows ok cap
    have high := finiteCols _ cap
    rw [Nat.add_comm] at high
    exact Nat.le_trans (A.colSub t r c (rowOR m t) first j hj _ ok) high

/-- In particular g squared at most k gives the linear-in-k square estimate
used by the dyadic Greedy payment argument. -/
theorem square_bootstrap (A : Extremal) (H k g : Nat) (kpos : 0<k) (gpos : 0<g) (square : g*g≤k)
    (finiteRows : ∀ n≤sampleSize H k, A.ext (stripSize H k g) n ≤ H*(k*stripSize H k g+g*n))
    (finiteCols : ∀ n≤sampleSize H g, A.ext n (stripSize H k g) ≤ H*(k*n+g*stripSize H k g))
    (r c : Nat) : A.ext r c ≤ 4*H*(2*H+1)*k*(r+c) := by
  have rect := extremal_bootstrap A H k g kpos gpos finiteRows finiteCols r c
  have a : k*r ≤ (2*H+1)*(k*r) := by rw [Nat.add_mul];simp
  have b := Nat.mul_le_mul_right c (Nat.mul_le_mul_left (2*H+1) square)
  have both := Nat.mul_le_mul_left (4*H) (Nat.add_le_add a b)
  have final := Nat.le_trans rect both
  have e : 4*H*((2*H+1)*(k*r) + (2*H+1)*k*c)=4*H*(2*H+1)*k*(r+c) := by
    generalize 2*H+1=d; simp only [Nat.mul_add,Nat.mul_assoc]
  exact e ▸ final

theorem sum_eq_on {n : Nat} {f g : Nat→Nat} (h : ∀i<n, f i=g i) : sum n f=sum n g := sum_congr h

theorem sum_le_on {n : Nat} {f g : Nat→Nat} (h : ∀i<n, f i≤g i) : sum n f≤sum n g := sum_le h

theorem range_sum (n : Nat) (f : Nat→Nat) : ((List.range n).map f).sum=sum n f := sum_rangeMap n f

theorem block_sum (t r : Nat) (f : Nat→Nat) :
    sum (t*r) f=sum r (fun i => sum t (fun j => f (t*i+j))) := sum_blocks t r f

theorem transpose_sum (r c : Nat) (f : Nat→Nat→Nat) :
    sum r (fun i => sum c (f i))=sum c (fun j => sum r (fun i => f i j)) := sum_swap r c f

theorem constant_sum (n a : Nat) : sum n (fun _ => a)=n*a := sum_const n a

end DequeMatrix
