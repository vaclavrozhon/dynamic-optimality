import Audits.TraversalCoreFinite
import Audits.TraversalCornerFamily
import Geometry.TraversalCalendarOscillator

/-! A uniform linear rectangular estimate for the physical split calendar.
The strip height parameter grows like the cube of the subdivision arity,
while its square stays bounded by an absolute multiple of the run budget. -/
namespace DequeTraversalCorner
open DequeMatrix DequeOscMatrix DequeOscFinite

private def clip (m : Matrix) (r c : Nat) : Matrix :=
  fun u v=>decide (u<r ∧ v<c) && m u v

private def field {k r c} {m : Matrix} (h : AvoidsCorner k m r c) : Field k AvoidsCorner where
  m:=clip m r c
  r:=r
  c:=c
  valid:=fun _ _ p=>of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
  excludes:=by
    let f : Mark (clip m r c) r c→Mark m r c := fun z=>
      ⟨z.row,z.col,z.rowBound,z.colBound,(Bool.and_eq_true_iff.mp z.hit).2⟩
    exact reflects_corner h f (fun _ _ lt=>lt) (fun _ _ lt=>lt)

private theorem literal {k r c} {m : Matrix} (h : AvoidsCorner k m r c) :
    (field h).count (List.range r) (List.range c)=mass m r c := by
  unfold Field.count
  have rows (i : Nat) (hi : i∈List.range r) :
      ((List.range c).filter ((field h).m i)).length=rowSum m i c := by
    rw [count_filter]
    unfold total rowSum
    rw [range_sum]
    apply sum_eq_on
    intro j hj
    simp [field,clip,bit,List.mem_range.mp hi,hj]
  unfold total
  rw [List.map_congr_left rows]
  exact range_sum _ _

theorem core_finite {k B d r c} {m : Matrix} (kp : 0<k) (bp : 0<B) (size : r≤B^d)
    (ok : AvoidsCorner k m r c) : mass m r c ≤ 5*(d+1)^3*(k*r+B^3*c) := by
  rw [←literal ok]
  have fin:=(field ok).corner_depth B bp d (List.range r) (List.range c) List.nodup_range
    List.pairwise_lt_range 0 (by
      intro u hu
      exact ⟨by omega,by simpa using Nat.lt_of_lt_of_le (List.mem_range.mp hu) size⟩)
  change _≤(d+1)^3*((2*k+3)*(List.range r).length+2*B*B*B*(List.range c).length) at fin
  simp only [List.length_range] at fin
  have rr:=Nat.mul_le_mul_right r (by omega : 2*k+3≤5*k)
  have cc:=Nat.mul_le_mul_right c (Nat.mul_le_mul_right (B^3) (by decide : 2≤5))
  have res : (2*k+3)*r+2*B*B*B*c≤5*(k*r+B^3*c) := by
    rw [Nat.mul_add]
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using Nat.add_le_add rr cc
  exact Nat.le_trans fin (Nat.le_trans (Nat.mul_le_mul_left _ res) (Nat.le_of_eq (by ac_rfl)))

def subdiv (k : Nat) := 2^(max 1 (k.log2/12))
def stripCoefficient : Nat := 2^24
def rectangleCoefficient : Nat := 4*stripCoefficient*(1+(2*stripCoefficient+1)*64)

private theorem subdiv_lower (k : Nat) : 2≤subdiv k :=
  Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_left _ _ : 1≤max 1 (k.log2/12))

private theorem order_bound (k : Nat) : k≤(subdiv k)^24 := by
  have q:=Nat.lt_log2_self (n:=k)
  have up : k.log2+1≤max 1 (k.log2/12)*24 := by
    have :=Nat.le_max_left 1 (k.log2/12)
    have :=Nat.le_max_right 1 (k.log2/12)
    omega
  have p:=Nat.pow_le_pow_right (by decide : 0<2) up
  rw [Nat.pow_mul] at p
  exact Nat.le_trans (Nat.le_of_lt q) p

private theorem sixth (k : Nat) (kp : 0<k) : ((subdiv k)^3)*((subdiv k)^3)≤64*k := by
  rw [←Nat.pow_add]
  change (subdiv k)^6≤64*k
  unfold subdiv
  by_cases small : k.log2/12≤1
  · rw [Nat.max_eq_left small]
    exact Nat.le_trans (by decide : (2^1)^6≤64) (by simpa using Nat.mul_le_mul_left 64 kp)
  · rw [Nat.max_eq_right (by omega : 1≤k.log2/12)]
    have enough:=(Nat.le_log2 (by omega : k≠0)).1 (by omega : k.log2/12*6≤k.log2)
    rw [Nat.pow_mul] at enough
    exact Nat.le_trans enough (by omega)

private theorem sizes (k : Nat) :
    let B:=subdiv k
    stripSize stripCoefficient k (B^3)≤B^100 ∧ sampleSize stripCoefficient (B^3)≤B^100 := by
  let B:=subdiv k
  have b : 2≤B:=subdiv_lower k
  have p : 0<B:=by omega
  have scale : 2*((2*stripCoefficient+1)*(2*stripCoefficient+1))≤B^73 :=
    Nat.le_trans (by decide : 2*((2*stripCoefficient+1)*(2*stripCoefficient+1))≤2^73)
      (Nat.pow_le_pow_left b _)
  have first : B^3*k≤B^27 := by
    have hi:=Nat.mul_le_mul_left (B^3) (order_bound k)
    change B^3*k≤B^3*B^24 at hi
    simpa only [←Nat.pow_add] using hi
  have second : B^3*B^3≤B^27 := by
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right p (by decide)
  have expand (a b : Nat) : 2*(tall stripCoefficient a*tall stripCoefficient b)=
      (2*((2*stripCoefficient+1)*(2*stripCoefficient+1)))*(a*b) := by
    unfold tall;ac_rfl
  change 2*(tall stripCoefficient (B^3)*tall stripCoefficient k)≤B^100 ∧
    2*(tall stripCoefficient (B^3)*tall stripCoefficient (B^3))≤B^100
  rw [expand,expand]
  exact ⟨Nat.le_trans (Nat.mul_le_mul scale first) (Nat.le_of_eq (Nat.pow_add B 73 27).symm),
    Nat.le_trans (Nat.mul_le_mul scale second) (Nat.le_of_eq (Nat.pow_add B 73 27).symm)⟩

/-- The same absolute coefficient applies to every threshold and every
pair of rectangular dimensions. -/
theorem rectangle {k r c : Nat} {m : Matrix} (kp : 0<k) (ok : AvoidsCorner k m r c) :
    mass m r c ≤ rectangleCoefficient*(k*max r c) := by
  let B:=subdiv k
  let g:=B^3
  let A:=cornerRule k
  have b:=subdiv_lower k
  have bp : 0<B:=by dsimp [B];omega
  have gp : 0<g:=Nat.pow_pos bp
  have test (u v : Nat) (cap : u≤B^100) : A.limit u v≤stripCoefficient*(k*u+g*v) := by
    have yes:=A.valid u v
    have raw:=core_finite (m:=flipCols (A.largest u v) v) kp bp cap yes
    rw [flip_mass_eq] at raw
    exact Nat.le_trans raw (Nat.mul_le_mul_right _ (by decide : 5*(100+1)^3≤stripCoefficient))
  have rt (v : Nat) (_ : v≤sampleSize stripCoefficient k) :
      A.limit (stripSize stripCoefficient k g) v≤stripCoefficient*(k*stripSize stripCoefficient k g+g*v) :=
    test _ _ (sizes k).1
  have ct (u : Nat) (cap : u≤sampleSize stripCoefficient g) :
      A.limit u (stripSize stripCoefficient k g)≤stripCoefficient*(k*u+g*stripSize stripCoefficient k g) :=
    test _ _ (Nat.le_trans cap (sizes k).2)
  have full:=extremal_bootstrap A.extremal stripCoefficient k g kp gp rt ct r c
  have bound:=A.bound r c (flipCols m c) (physical_flip ok)
  rw [flip_mass_eq] at bound
  change A.limit r c≤4*stripCoefficient*(k*r+(2*stripCoefficient+1)*(g*g)*c) at full
  have row:=Nat.mul_le_mul_left k (Nat.le_max_left r c)
  have col:=Nat.mul_le_mul (sixth k kp) (Nat.le_max_right r c)
  have mass : k*r+(2*stripCoefficient+1)*(g*g)*c≤
      (1+(2*stripCoefficient+1)*64)*(k*max r c) := by
    rw [Nat.add_mul 1 ((2*stripCoefficient+1)*64),Nat.one_mul]
    apply Nat.add_le_add row
    simpa only [g,B,Nat.mul_assoc] using Nat.mul_le_mul_left (2*stripCoefficient+1) col
  exact Nat.le_trans bound (Nat.le_trans full
    (Nat.le_trans (Nat.mul_le_mul_left _ mass) (Nat.le_of_eq (by unfold rectangleCoefficient;ac_rfl))))

end DequeTraversalCorner

namespace DequeTraversal.Trace
open DequeMatrix DequeOscMatrix DequeTraversalCorner
variable {n : Nat} (A : Trace n)

/-- Arbitrary specified subsets and independent consecutive ordered
aggregations of the two spatial axes, with one actual low-run witness
per occupied coarse cell. -/
theorem physical_calendar_rectangle {d : Bool} {m : Matrix} {r c K : Nat}
    (rep : DequeOscMatrix.Mark m r c→A.SpatialEntry d)
    (row : ∀a b,a.row<b.row→(rep a).row<(rep b).row)
    (col : ∀a b,a.col<b.col→(rep a).col<(rep b).col)
    (light : ∀e,(A.switchInto d (rep e).key).length≤K) :
    mass m r c≤rectangleCoefficient*((K+1)*max r c) :=
  rectangle (Nat.succ_pos _) (A.physical_corner_avoids rep row col light)

end DequeTraversal.Trace
