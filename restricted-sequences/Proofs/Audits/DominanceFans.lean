import Audits.PhysicalSpan
import Std

/-! Complementary temporal triangles yield a q=2 rank-reduction step.
The finite integer certificates here allow zero spans along saturated arcs. -/

namespace DequeDominance

structure Site where
  x : Nat
  gap : Nat
  y : Nat
  deriving DecidableEq, Repr

def Site.span (s : Site) := s.x+s.gap+s.y

def dom (a b : Nat) : Bool := decide (0<a ∧ 2*b≤a)

def indicator (p : Bool) := if p then 1 else 0

def Site.a (s : Site) := indicator (dom s.x s.gap)+indicator (dom s.y s.gap)
def Site.d (s : Site) := indicator (dom s.gap s.x)+indicator (dom s.gap s.y)

def Site.noBig (s : Site) : Bool := decide (0<s.span ∧ s.a=0)
def Site.bothSmall (s : Site) : Bool := decide (s.d=2)

def safe (x gap y : Nat) : Prop :=
  (x=0 ∧ gap=0 ∧ y=0) ∨ (0<gap ∧ ((2*x≤gap ∧ 2*gap≤y) ∨ (2*y≤gap ∧ 2*gap≤x)))

instance (x gap y : Nat) : Decidable (safe x gap y) := inferInstanceAs (Decidable (_ ∨ _))

def Site.failed (s : Site) : Bool := decide (¬safe s.x s.gap s.y)

private theorem classify (s : Site) :
    indicator s.failed+s.d ≤ 2*(indicator s.noBig+indicator s.bothSmall)+s.a := by
  unfold Site.failed safe Site.a Site.d Site.noBig Site.bothSmall Site.a Site.d
  unfold indicator dom Site.span
  simp only [decide_eq_true_eq]
  by_cases p : 0<s.x ∧ 2*s.gap≤s.x <;> by_cases q : 0<s.y ∧ 2*s.gap≤s.y <;>
    by_cases r : 0<s.gap ∧ 2*s.x≤s.gap <;> by_cases t : 0<s.gap ∧ 2*s.y≤s.gap <;>
    simp [p,q,r,t] <;> (repeat' split) <;> omega

private theorem no_big_length {s : Site} (h : s.noBig) : s.span≤5*s.gap := by
  simp only [Site.noBig,decide_eq_true_eq] at h
  obtain ⟨pos,h⟩ := h
  unfold Site.a indicator dom at h
  unfold Site.span at *
  simp only [decide_eq_true_eq] at h
  split at h <;> split at h <;> omega

private theorem both_small_length {s : Site} (h : s.bothSmall) : s.span≤2*s.gap := by
  simp only [Site.bothSmall,decide_eq_true_eq] at h
  unfold Site.d indicator dom at h
  unfold Site.span
  simp only [decide_eq_true_eq] at h
  split at h <;> split at h <;> omega

private theorem noBig_empty (s : Site) (h : s.span=0) : s.noBig=false := by simp [Site.noBig,h]

private theorem bothSmall_empty (s : Site) (h : s.span=0) : s.bothSmall=false := by
  unfold Site.span at h
  obtain ⟨a,b,c⟩ : s.x=0 ∧ s.gap=0 ∧ s.y=0 := by omega
  simp [Site.bothSmall,Site.d,indicator,dom,a,b,c]

private def weight (xs : List α) (f : α→Nat) := (xs.map f).sum

private theorem add_weight (xs : List α) (f g : α→Nat) :
    weight xs (fun x => f x+g x) = weight xs f+weight xs g := by
  induction xs <;> simp_all [weight] <;> omega

private theorem indicator_weight (xs : List α) (p : α→Bool) :
    weight xs (fun s => indicator (p s))=(xs.filter p).length := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => cases h : p x <;> simp [weight,indicator,h] at * <;> omega

structure Fan where
  width : Nat
  sites : List Site
  cover : ∀ s∈sites, s.span=width
  ordered : sites.Pairwise (fun p q => p.x+p.gap≤q.x)

namespace Fan

private theorem disjoint_gaps (xs : List Site) (lower upper : Nat)
    (range : ∀ s∈xs, lower≤s.x ∧ s.x+s.gap≤upper)
    (ordered : xs.Pairwise (fun p q => p.x+p.gap≤q.x)) : weight xs Site.gap≤upper-lower := by
  induction xs generalizing lower with
  | nil => simp [weight]
  | cons p ps ih =>
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp ordered
    have pIn := range p List.mem_cons_self
    have rest := ih (p.x+p.gap) (fun s hs =>
      ⟨apart s hs,(range s (List.mem_cons_of_mem _ hs)).2⟩) tail
    change p.gap+weight ps Site.gap≤upper-lower
    omega

private theorem volume (F : Fan) : weight F.sites Site.gap≤F.width := by
  apply disjoint_gaps F.sites 0 F.width _ F.ordered
  intro p hp
  have h := F.cover p hp
  unfold Site.span at h
  omega

private theorem mark_mass (xs : List Site) (p : Site→Bool) (w c : Nat)
    (each : ∀s∈xs, p s → w≤c*s.gap) : w*(xs.filter p).length≤c*weight xs Site.gap := by
  induction xs with
  | nil => simp [weight]
  | cons s ss ih =>
    have rest := ih (fun t ht => each t (List.mem_cons_of_mem _ ht))
    cases mark : p s with
    | false => simp [weight,Nat.mul_add,mark] at *; omega
    | true =>
      have hit := each s List.mem_cons_self mark
      simp [weight,Nat.mul_succ,Nat.mul_add,mark] at *; omega

private theorem small_marks (F : Fan) (p : Site→Bool) (c : Nat)
    (zero : ∀ s, s.span=0 → p s=false) (price : ∀s, p s → s.span≤c*s.gap) :
    (F.sites.filter p).length≤c := by
  by_cases flat : F.width=0
  · have empty : F.sites.filter p=[] := List.filter_eq_nil_iff.mpr (fun s hs => by
      have := zero s ((F.cover _ hs).trans flat); simp [this])
    simp [empty]
  · have hits := mark_mass F.sites p F.width c (fun s hs b => (F.cover s hs) ▸ (price s b))
    have upper := Nat.mul_le_mul_left c F.volume
    rw [Nat.mul_comm c F.width] at upper
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hits upper) (by omega)

theorem rare_ends (F : Fan) : (F.sites.filter Site.noBig).length≤5 ∧
    (F.sites.filter Site.bothSmall).length≤2 :=
  ⟨F.small_marks _ 5 noBig_empty (fun _ => no_big_length),
   F.small_marks _ 2 bothSmall_empty (fun _ => both_small_length)⟩

end Fan

def leftPair (s : Site) := (s.x,s.gap)
def rightPair (s : Site) := (s.gap,s.y)

private theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem one_fee (xs : List α) (f : α→Bool) : weight xs (fun x => indicator (f x))≤xs.length := by
  rw [indicator_weight]; exact List.length_filter_le _ _

/-- Offset by one P-move exchanges the adjacent gap-pairs (x,gap) and
(gap,y) except at the declared finite end lists. Each missing pair costs
at most one indicator in the requested direction. -/
theorem pair_balance (sites : List Site) (lo ro : List (Nat×Nat))
    (shift : (sites.map leftPair++lo).Perm (sites.map rightPair++ro)) :
    weight sites Site.a ≤ weight sites Site.d + lo.length + ro.length := by
  let forward := fun p : Nat×Nat => dom p.1 p.2
  let back := fun p : Nat×Nat => dom p.2 p.1
  have forwardSum := perm_sum (shift.map (fun p => indicator (forward p)))
  have backSum := perm_sum (shift.map (fun p => indicator (back p)))
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def] at forwardSum backSum
  have loBound := one_fee lo back
  have roBound := one_fee ro forward
  unfold Site.a Site.d
  rw [add_weight,add_weight]
  simp only [weight,forward,back,leftPair,rightPair] at *
  omega

private theorem classification_sum (xs : List Site) :
    (xs.filter Site.failed).length+weight xs Site.d ≤
      2*((xs.filter Site.noBig).length+(xs.filter Site.bothSmall).length)+weight xs Site.a := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    have one := classify x
    cases f : x.failed <;> cases a : x.noBig <;> cases d : x.bothSmall <;>
      simp only [weight,List.map_cons,List.sum_cons,List.filter,f,a,d,List.length_cons] at ih ⊢ <;>
      simp [indicator,f,a,d] at one <;> omega

private theorem fan_ends (fans : List Fan) :
    ((fans.flatMap Fan.sites).filter Site.noBig).length + ((fans.flatMap Fan.sites).filter Site.bothSmall).length ≤
      7*fans.length := by
  induction fans with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨small,both⟩ := f.rare_ends
    simp only [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons,Nat.mul_succ]
    omega

/-- Except for fourteen sites per uninterrupted fan and the partial-shift
boundary, a nonflat triple is strongly increasing or strongly decreasing
on BOTH consecutive pairs of gaps. -/
theorem irregular_sites (fans : List Fan) (lo ro : List (Nat×Nat))
    (shift : ((fans.flatMap Fan.sites).map leftPair++lo).Perm
      ((fans.flatMap Fan.sites).map rightPair++ro)) :
    ((fans.flatMap Fan.sites).filter Site.failed).length ≤ 14*fans.length+lo.length+ro.length := by
  have part := classification_sum (fans.flatMap Fan.sites)
  have rare := fan_ends fans
  have balanced := pair_balance _ lo ro shift
  omega

private theorem right_rise {a b c : Nat} (sa : safe a b c) (incr : a<b) :
    2*a≤b ∧ 2*b≤c ∧ b<c := by unfold safe at sa; omega

private theorem right_flat {a b c : Nat} (sa : safe a b c) (same : a=b) : a=0 ∧ b=0 ∧ c=0 := by
  unfold safe at sa; omega

private theorem right_fall {a b c : Nat} (sa : safe a b c) (decr : b<a) :
    2*b≤a ∧ 2*c≤b ∧ c<b := by unfold safe at sa; omega

private theorem log_mono {a b : Nat} (h : a≤b) : a.log2≤b.log2 := by
  by_cases z : a=0
  · simp [z,Nat.log2_zero]
  · exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le z) h)

private theorem double_log {a b : Nat} (pos : 0<a) (h : 2*a≤b) : a.log2<b.log2 := by
  have inc := log_mono h
  rw [Nat.log2_two_mul (by omega)] at inc
  omega

/-- Signed logarithmic rank and its translation into a bounded natural
rank. Current is H(G(v))-H(v), and future the same expression at G(v). -/
def signed (current future : Nat) : Int :=
  if current≤future then (current.log2 : Int) else -(current.log2 : Int)

def recoded (cap current future : Nat) : Nat := ((cap.log2 : Int)+signed current future).toNat

/-- Seven consecutive gap lengths and their five overlapping certified
sites decide the sign consistently. All-zero portions stay equal. Every
previously positive first arc strictly advances. -/
theorem seven_signed (a b c d e f g : Nat)
    (one : safe a b c) (two : safe b c d) (three : safe c d e)
    (four : safe d e f) (five : safe e f g) :
    signed (a+b+c) (d+e+f) ≤ signed (b+c+d) (e+f+g) ∧
    (0<a → signed (a+b+c) (d+e+f) < signed (b+c+d) (e+f+g)) := by
  rcases Nat.lt_trichotomy a b with up | same | down
  · obtain ⟨ab,bc,bc'⟩ := right_rise one up
    obtain ⟨_,cd,cd'⟩ := right_rise two bc'
    obtain ⟨_,de,de'⟩ := right_rise three cd'
    obtain ⟨_,ef,ef'⟩ := right_rise four de'
    obtain ⟨_,fg,fg'⟩ := right_rise five ef'
    have ranks := double_log (a:=a+b+c) (b:=b+c+d) (by omega) (by omega)
    have s : a+b+c≤d+e+f := by omega
    have t : b+c+d≤e+f+g := by omega
    simp only [signed,s,t,↓reduceIte]
    omega
  · obtain ⟨az,bz,cz⟩ := right_flat one same
    obtain ⟨_,_,dz⟩ := right_flat two (by omega)
    obtain ⟨_,_,ez⟩ := right_flat three (by omega)
    obtain ⟨_,_,fz⟩ := right_flat four (by omega)
    obtain ⟨_,_,gz⟩ := right_flat five (by omega)
    simp [az,bz,cz,dz,ez,fz,gz]
  · obtain ⟨ab,bc,bc'⟩ := right_fall one down
    obtain ⟨_,cd,cd'⟩ := right_fall two bc'
    obtain ⟨_,de,de'⟩ := right_fall three cd'
    obtain ⟨_,ef,ef'⟩ := right_fall four de'
    obtain ⟨_,fg,fg'⟩ := right_fall five ef'
    have ranks := double_log (a:=b+c+d) (b:=a+b+c) (by omega) (by omega)
    have s : ¬a+b+c≤d+e+f := by omega
    have t : ¬b+c+d≤e+f+g := by omega
    simp only [signed,s,t,↓reduceIte]
    omega

private theorem signed_limits (cap current future : Nat) (bounded : current≤cap) :
    -(cap.log2 : Int)≤signed current future ∧ signed current future≤cap.log2 := by
  have size := log_mono bounded
  unfold signed; split <;> omega

theorem recoded_range (B current future : Nat) (bounded : current≤B) :
    recoded B current future≤2*B.log2 := by
  have limits := signed_limits B current future bounded
  unfold recoded
  omega

theorem seven_recoded (a b c d e f g B : Nat) (capA : a+b+c≤B) (capB : b+c+d≤B)
    (one : safe a b c) (two : safe b c d) (three : safe c d e)
    (four : safe d e f) (five : safe e f g) :
    recoded B (a+b+c) (d+e+f) ≤ recoded B (b+c+d) (e+f+g) ∧
    (0<a → recoded B (a+b+c) (d+e+f) < recoded B (b+c+d) (e+f+g)) := by
  have advance := seven_signed a b c d e f g one two three four five
  have low := signed_limits B _ (d+e+f) capA
  have high := signed_limits B _ (e+f+g) capB
  unfold recoded
  omega

private theorem binary_volume (n : Nat) (large : 3≤n) : 2*(n+1)≤2^n := by
  let z := n-3
  have repr : n=z+3 := by dsimp [z]; omega
  rw [repr]
  induction z with
  | zero => decide
  | succ z ih =>
    have pow : 2^(z+1+3)=2^(z+3)*2 := Nat.pow_succ 2 (z+3)
    rw [pow]
    omega

private theorem two_logs (n : Nat) (large : 8≤n) : 2*(2*n).log2≤n := by
  have nz : n≠0 := by omega
  have lv : 3≤n.log2 := (Nat.le_log2 nz).2 (by change 8≤n; exact large)
  rw [Nat.log2_two_mul nz]
  exact Nat.le_trans (binary_volume n.log2 lv) (Nat.log2_self_le nz)

private theorem cap_twice (n : Nat) : 2*(2*n.log2).log2≤max 16 n.log2 := by
  by_cases large : 8≤n.log2
  · exact Nat.le_trans (two_logs n.log2 large) (Nat.le_max_right _ _)
  · have small := log_mono (by omega : 2*n.log2≤16)
    have val : (16:Nat).log2=4 := by decide
    omega

/-- A finite iteration interface: the first argument bounds the row-rank
range, the second bounds all defects *including* the fixed input budget.
Each genuine recoding may multiply the latter by C. The stop cap is a fixed
sixteen, uniformly in the starting rank and without a real limit argument. -/
theorem iterate_rank (F : Nat→Nat→Prop) (C : Nat) (pos : 0<C)
    (relax : ∀ n m n' m', n≤n' → m≤m' → F n m → F n' m')
    (step : ∀ n m, F n m → F (2*n.log2) (C*m)) (n m : Nat) (seed : F n m) :
    F 16 (C^(2*DequeTransport.Trace.logStar n)*m) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases small : n≤16
    · apply relax n m 16 _ small _ seed
      have one := Nat.one_le_pow (2*DequeTransport.Trace.logStar n) C pos
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right m one
    · have inner : 2≤n := by omega
      have tiny : n.log2<n := (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
      have twice := step _ _ (step _ _ seed)
      have bounded := cap_twice n
      have eq : DequeTransport.Trace.logStar n = 1+DequeTransport.Trace.logStar n.log2 := by
        rw [DequeTransport.Trace.logStar.eq_def n]; simp [inner]
      have scale : C^(2*DequeTransport.Trace.logStar n)*m =
          C^(2*DequeTransport.Trace.logStar n.log2)*(C*(C*m)) := by
        rw [eq,show 2*(1+DequeTransport.Trace.logStar n.log2)=2*DequeTransport.Trace.logStar n.log2+2 by omega,Nat.pow_add]
        simp [Nat.pow_succ,Nat.mul_assoc]
      rw [scale]
      by_cases final : n.log2≤16
      · rw [Nat.max_eq_left final] at bounded
        have one := Nat.one_le_pow (2*DequeTransport.Trace.logStar n.log2) C pos
        have budget := Nat.mul_le_mul_right (C*(C*m)) one
        rw [Nat.one_mul] at budget
        exact relax _ _ _ _ bounded budget twice
      · rw [Nat.max_eq_right (by omega : 16≤n.log2)] at bounded
        have next := relax _ _ n.log2 _ bounded (Nat.le_refl _) twice
        exact ih n.log2 tiny _ next

open DequeTransport

def rowSpan (T : Trace) (h : Nat→Nat) (v : Nat) : Nat := h (T.G v)-h v

def rowRank (T : Trace) (h : Nat→Nat) (B v : Nat) : Nat :=
  recoded B (rowSpan T h v) (rowSpan T h (T.G v))

theorem rowRank_bound (T : Trace) (h : Nat→Nat) (B : Nat) (cap : ∀v, h v≤B) (v : Nat) :
    rowRank T h B v≤2*B.log2 := by
  apply recoded_range
  unfold rowSpan
  have := cap (T.G v); omega

def chainGap (h : Nat→Nat) (v : Nat→Slot) (i : Nat) :=
  h (v (i+1)).row - h (v i).row

/-- Verification at the genuine P-chain interface. The cap may be shared by
all rows. Neither the third-step endpoint G(v) nor the signed height assigned
to any vertex is selected specially for this chain. -/
theorem true_seven (T : Trace) (h : Nat→Nat) (B : Nat) (v : Nat→Slot)
    (cap : ∀i, h i≤B)
    (chain : ∀i<7, T.P (v i)=some (v (i+1)))
    (order : ∀i<7, h (v i).row≤h (v (i+1)).row)
    (sites : ∀i<5, safe (chainGap h v i) (chainGap h v (i+1)) (chainGap h v (i+2))) :
    rowRank T h B (v 0).row≤rowRank T h B (v 1).row ∧
    (h (v 0).row<h (v 1).row → rowRank T h B (v 0).row<rowRank T h B (v 1).row) := by
  have three (i : Nat) (ok : i+2<7) : (v (i+3)).row=T.G (v i).row :=
    T.three_return (chain i (by omega)) (chain (i+1) (by omega)) (chain (i+2) ok)
  have shifts (i : Nat) (ok : i+2<7) :
      rowSpan T h (v i).row = chainGap h v i+chainGap h v (i+1)+chainGap h v (i+2) := by
    have h0 := order i (by omega)
    have h1 := order (i+1) (by omega)
    have h2 := order (i+2) ok
    unfold rowSpan chainGap
    rw [←three i ok]
    change h (v (i+1)).row≤h (v (i+2)).row at h1
    change h (v (i+2)).row≤h (v (i+3)).row at h2
    change h (v (i+3)).row-h (v i).row = (h (v (i+1)).row-h (v i).row)+
      (h (v (i+2)).row-h (v (i+1)).row)+(h (v (i+3)).row-h (v (i+2)).row)
    omega
  have sz (i : Nat) (ok : i+2<7) :
      chainGap h v i+chainGap h v (i+1)+chainGap h v (i+2)≤B := by
    rw [←shifts i ok]; unfold rowSpan
    have := cap (T.G (v i).row); omega
  have recode := seven_recoded (chainGap h v 0) (chainGap h v 1) (chainGap h v 2)
    (chainGap h v 3) (chainGap h v 4) (chainGap h v 5) (chainGap h v 6) B
    (sz 0 (by decide)) (sz 1 (by decide)) (sites 0 (by decide)) (sites 1 (by decide))
    (sites 2 (by decide)) (sites 3 (by decide)) (sites 4 (by decide))
  unfold rowRank
  rw [←three 0 (by decide),←three 1 (by decide),shifts 0 (by decide),
      shifts 1 (by decide),shifts 3 (by decide),shifts 4 (by decide)]
  refine ⟨recode.1,fun positive => recode.2 ?_⟩
  change 0<h (v 1).row-h (v 0).row
  omega

end DequeDominance
