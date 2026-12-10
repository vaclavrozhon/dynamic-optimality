import Audits.SoftShared

/-! Absolute rectangle estimate for a freely row-grouped middle tuple.
The numerical large-arity choice uses exactly the same finite tests as
for the one-middle-entry oscillator. -/
namespace DequeSoft
open DequeMatrix DequeOscMatrix DequeOscFinite

def rule (k b : Nat) (bp : 0<b) : OrderedRule where
  allows:=DequeSoft.Avoids k b
  zero:=by intro r c p;have := p.guard.hit; contradiction
  pull:=fun h f rows cols=>reflects h f rows cols
  copies:=fun h _=>diagonal_avoids bp h

private def clipped (m : Matrix) (r c : Nat) : Matrix :=
  fun u v=>decide (u<r ∧ v<c) && m u v

private def field {k b r c} {m : Matrix} (h : DequeSoft.Avoids k b m r c) : SoftField k b where
  m:=clipped m r c
  r:=r
  c:=c
  valid:=fun _ _ p=>of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
  excludes:=by
    let f : Mark (clipped m r c) r c→Mark m r c := fun z=>
      ⟨z.row,z.col,z.rowBound,z.colBound,(Bool.and_eq_true_iff.mp z.hit).2⟩
    exact reflects h f (fun _ _ lt=>lt) (fun _ _ lt=>lt)

private theorem literal {k b r c} {m : Matrix} (h : DequeSoft.Avoids k b m r c) :
    (field h).count (List.range r) (List.range c)=mass m r c := by
  unfold Field.count
  have rows (i : Nat) (hi : i∈List.range r) :
      ((List.range c).filter ((field h).m i)).length=rowSum m i c := by
    rw [count_filter]
    unfold total rowSum
    rw [range_sum]
    apply sum_eq_on
    intro j hj
    simp [field,clipped,bit,List.mem_range.mp hi,hj]
  unfold total
  rw [List.map_congr_left rows]
  exact range_sum _ _

theorem finite_rect {k b r c} {m : Matrix} (bp : 0<b) (small : b≤k)
    (B d : Nat) (Bpos : 0<B) (size : r≤B^d) (h : DequeSoft.Avoids k b m r c) :
    mass m r c≤4*(d+1)^2*((2*k)*r+(B*B)*c) := by
  rw [←literal h]
  exact finite_field (field h) (shared _ small) B d (by omega) Bpos size

def coefficient : Nat := 2*(4*H*(1+(2*H+1)*16))

theorem soft_rectangle {k b r c} {m : Matrix} (bp : 0<b) (small : b≤k)
    (h : DequeSoft.Avoids k b m r c) :
    mass m r c≤coefficient*(k*max r c) := by
  let p := 2*k
  let B := arity p
  let g := B*B
  let A := rule k b bp
  have pp : 0<p := by dsimp [p];omega
  have lb : 2≤B := arity_lower _
  have gp : 0<g := Nat.mul_pos (by omega) (by omega)
  have test (u v : Nat) (cap : u≤B^50) :
      A.limit u v≤H*(p*u+g*v) := by
    have present := A.valid u v
    have base := finite_rect bp small B 50 (by omega) cap present
    exact Nat.le_trans base (Nat.mul_le_mul_right _ (by decide : 4*(50+1)^2≤H))
  have rowTest (v : Nat) (_hv : v≤sampleSize H p) :
      A.limit (stripSize H p g) v≤H*(p*stripSize H p g+g*v) :=
    test _ _ (sized p).1
  have colTest (u : Nat) (hu : u≤sampleSize H g) :
      A.limit u (stripSize H p g)≤H*(p*u+g*stripSize H p g) :=
    test _ _ (Nat.le_trans hu (sized p).2)
  have ext := extremal_bootstrap A.extremal H p g pp gp rowTest colTest r c
  have first := Nat.le_trans (A.bound _ _ _ h) ext
  have row := Nat.mul_le_mul_left p (Nat.le_max_left r c)
  have col := Nat.mul_le_mul (Nat.mul_le_mul_left (2*H+1) (square_arity p pp)) (Nat.le_max_right r c)
  have hi := Nat.le_trans first (Nat.mul_le_mul_left (4*H) (Nat.add_le_add row col))
  have eq : 4*H*(p*max r c+(2*H+1)*(16*p)*max r c)=coefficient*(k*max r c) := by
    unfold coefficient
    have add : p*max r c+(2*H+1)*(16*p)*max r c=(1+(2*H+1)*16)*(p*max r c) := by
      rw [Nat.add_mul 1 ((2*H+1)*16) (p*max r c),Nat.one_mul];ac_rfl
    rw [add]
    dsimp [p]
    ac_rfl
  exact Nat.le_trans hi (Nat.le_of_eq eq)

end DequeSoft
