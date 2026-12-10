import Audits.HorizontalCost
import Audits.HorizontalThinning

/-! Uniform linear density bound for the genuine single-row horizontal
tuple oscillator, using the five-row chunk construction and power-of-five
padding. Both constants are uniform in the rectangle dimension, the
number of side pairs and the length of the horizontal tuple. -/
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix

def singletonCoefficient : Nat := 4*16384*(1+(2*16384+1)*16)
def chunkCoefficient : Nat := 25*singletonCoefficient+5

private theorem power_bound {k : Nat} (pos : 0<k) (j : Nat) :
    ∀m : Matrix,AvoidDouble k m (5^j) (5^j) →
      mass m (5^j) (5^j) ≤ chunkCoefficient*(k*5^j) := by
  induction j with
  | zero =>
    intro m _
    have c : 1≤chunkCoefficient := by decide
    have price:=Nat.mul_le_mul c pos
    cases h:m 0 0 with
    | false => simp [mass,rowSum,sum,h]
    | true => simpa [mass,rowSum,sum,h] using price
  | succ j ih =>
    intro m ok
    rw [Nat.pow_succ'] at ok ⊢
    let n := 5^j
    have raw := chunk_recurrence ok
    have projected := ih (endMatrix m n) (end_avoids ok)
    have simple : mass (denseMatrix m n) n n≤singletonCoefficient*(k*n) :=
      DequeOscFinite.square k pos n (denseMatrix m n) (dense_base ok)
    have cap : 2*k+3≤5*k := by omega
    have tall := Nat.mul_le_mul_left n cap
    have prod : n*(5*k)=5*(k*n) := by ac_rfl
    rw [prod] at tall
    change mass m (5*n) (5*n)≤chunkCoefficient*(k*(5*n))
    have eq : chunkCoefficient*(k*(5*n))=
        4*(chunkCoefficient*(k*n))+25*(singletonCoefficient*(k*n))+5*(k*n) := by
      let x:=k*n
      rw [show k*(5*n)=5*x by dsimp [x];ac_rfl]
      change chunkCoefficient*(5*x)=4*(chunkCoefficient*x)+25*(singletonCoefficient*x)+5*x
      calc chunkCoefficient*(5*x)=(4*chunkCoefficient+chunkCoefficient)*x := by
             rw [←Nat.mul_assoc];congr 1
           _ = 4*(chunkCoefficient*x)+chunkCoefficient*x := by rw [Nat.add_mul,Nat.mul_assoc]
           _ = _ := by
             conv => lhs; rhs; unfold chunkCoefficient
             rw [Nat.add_mul,Nat.mul_assoc 25,Nat.add_assoc]
    rw [eq]
    change mass (endMatrix m n) n n≤chunkCoefficient*(k*n) at projected
    change mass m (5*n) (5*n)≤4*mass (endMatrix m n) n n+25*mass (denseMatrix m n) n n+n*(2*k+3) at raw
    omega

private def pad (m : Matrix) (r c : Nat) : Matrix := fun i j=>if i<r ∧ j<c then m i j else false

private theorem pad_hit {m : Matrix} {r c i j : Nat} (h : pad m r c i j=true) :
    i<r ∧ j<c ∧ m i j=true := by
  by_cases e:i<r ∧ j<c
  · exact ⟨e.1,e.2,by simpa [pad,e] using h⟩
  · simp [pad,e] at h

private theorem pad_double {m : Matrix} {k r c a b : Nat} (ok : AvoidDouble k m r c) :
    AvoidDouble k (pad m r c) a b := by
  apply double_iff.mpr
  intro G x y cx xy yg hx hy
  let f (v : Mark (pad m r c) a b) : Mark m r c :=
    ⟨v.row,v.col,(pad_hit v.hit).1,(pad_hit v.hit).2.1,(pad_hit v.hit).2.2⟩
  let F:=G.map f G.later (pad_hit hx).1 (fun _ _ e=>e) (fun _ _ e=>e) (fun _ e=>e) (fun _ e=>e)
  exact double_iff.mp ok F x y cx xy yg (pad_hit hx).2.2 (pad_hit hy).2.2

private theorem sum_prefix {r a : Nat} (h : r≤a) (f : Nat→Nat) : sum r f≤sum a f := by
  induction a with
  | zero =>
    have eq : r=0 := by omega
    subst r;exact Nat.le_refl _
  | succ a ih =>
    by_cases eq:r=a+1
    · subst r;exact Nat.le_refl _
    · have := ih (by omega);change sum r f≤sum a f+f a;omega

private theorem pad_dominates {m : Matrix} {r c a : Nat} (hr : r≤a) (hc : c≤a) :
    mass m r c≤mass (pad m r c) a a := by
  calc mass m r c≤sum r (fun i=>rowSum (pad m r c) i a) := by
        apply sum_le_on
        intro i hi
        calc rowSum m i c=rowSum (pad m r c) i c := sum_eq_on (by intro j hj;simp [pad,hi,hj])
             _ ≤ rowSum (pad m r c) i a := sum_prefix hc _
       _≤_ := sum_prefix hr _

private theorem near_power {n : Nat} (pos : 0<n) : ∃j : Nat,n≤5^j ∧ 5^j≤5*n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e:n=0
    · subst n;exact ⟨0,by decide,by decide⟩
    · obtain ⟨j,lo,hi⟩:=ih (by omega)
      by_cases room:n+1≤5^j
      · exact ⟨j,room,by omega⟩
      · exact ⟨j+1,by rw [Nat.pow_succ'];omega,by rw [Nat.pow_succ'];omega⟩

theorem double_rectangle {k r c : Nat} {m : Matrix} (pos : 0<k) (ok : AvoidDouble k m r c) :
    mass m r c ≤ (5*chunkCoefficient)*(k*max r c) := by
  let n:=max r c
  by_cases empty : n=0
  · have rr : r=0 := by simp [n] at empty;omega
    subst r;simp [mass,sum]
  · obtain ⟨j,lo,hi⟩:=near_power (show 0<n by omega)
    have charge:=power_bound pos j (pad m r c) (pad_double ok)
    have cover:=pad_dominates (Nat.le_trans (Nat.le_max_left _ _) lo) (Nat.le_trans (Nat.le_max_right _ _) lo) (m:=m)
    have growth := Nat.mul_le_mul_left chunkCoefficient (Nat.mul_le_mul_left k hi)
    calc mass m r c ≤ chunkCoefficient*(k*5^j) := Nat.le_trans cover charge
         _ ≤ chunkCoefficient*(k*(5*n)) := growth
         _ = _ := by dsimp [n];ac_rfl

theorem horizontal_rectangle {k r c b : Nat} {m : Matrix}
    (pos : 0<k) (bp : 0<b) (ok : AvoidMany k b m r c) :
    mass m r c≤b*((5*chunkCoefficient)*(k*max r c)+r) :=
  Thinning.many_budget bp ok (fun _ h=>double_rectangle pos h)

end DequeHorizontal
