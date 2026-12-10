module
public import SplayLaminar.StageCounts
public import SplayLaminar.Clock
import Mathlib.Tactic

/-! The initial spatial block is the whole universe. All later active
widths round down to powers of two and hence nest without rounding loss
at internal parent endpoints. -/
@[expose] public section
namespace SplayLaminar
open Finset
noncomputable section

def box (g w x : Nat) : Band := ⟨x/w*w, min g ((x/w+1)*w)⟩

theorem box_has {g w x y : Nat} (pos : 0<w) :
    (box g w x).Has y ↔ y<g ∧ y/w=x/w := by
  change x/w*w≤y ∧ y<min g ((x/w+1)*w) ↔ _
  rw [lt_min_iff,←Nat.le_div_iff_mul_le pos,←Nat.div_lt_iff_lt_mul pos]
  omega

theorem box_valid {g w x : Nat} (pos : 0<w) (live : x<g) : (box g w x).Valid g := by
  have mem := (box_has (g:=g) (w:=w) (x:=x) (y:=x) pos).2 ⟨live,rfl⟩
  exact ⟨mem.1.trans_lt mem.2,min_le_left _ _⟩

theorem box_nested {g x a b : Nat} (live : x<g) (le : a≤b) :
    (box g (2^a) x).Within (box g (2^b) x) := by
  have q : ∀y,(box g (2^a) x).Has y → (box g (2^b) x).Has y := by
    intro y h
    obtain ⟨yg,same⟩ := (box_has (Nat.two_pow_pos _)).1 h
    apply (box_has (Nat.two_pow_pos _)).2
    refine ⟨yg,?_⟩
    have eq : b=a+(b-a) := by omega
    rw [eq,pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,same]
  let B := box g (2^a) x
  have val := box_valid (Nat.two_pow_pos a) live
  have pos : B.lo < B.hi := val.1
  have first := (q B.lo ⟨le_refl _,pos⟩).1
  have bmem : B.Has (B.hi-1) := ⟨by omega,by omega⟩
  have last := (q (B.hi-1) bmem).2
  exact ⟨first,by change B.hi≤_;omega⟩

theorem box_width (g w x : Nat) : (box g w x).hi-(box g w x).lo ≤ w := by
  change min g ((x/w+1)*w)-x/w*w ≤ w
  have h := min_le_right g ((x/w+1)*w)
  rw [Nat.add_mul,Nat.one_mul] at h ⊢
  omega

def exponent (j g k : Nat) : Nat :=
  if k=0 then Nat.clog 2 g
  else if k≤clock j g then Nat.log2 (iterate (row j) k g) else 0

theorem scale_active {j g k : Nat} (h : k<clock j g) :
    cutoff < iterate (row j) k g := by
  have al := clock_galois (j:=j) (x:=g) (t:=k)
  omega

theorem scale_step {j g k : Nat} (h : k<clock j g) :
    iterate (row j) (k+1) g < iterate (row j) k g := row_drops _ _ (scale_active h)

theorem scale_le_input {j g : Nat} : ∀k, k≤clock j g → iterate (row j) k g≤g := by
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro h
    exact (scale_step (by omega : k<clock j g)).le.trans (ih (by omega))

theorem exponent_down (j g k : Nat) : exponent j g (k+1) ≤ exponent j g k := by
  by_cases active : k<clock j g
  · have tidy : k+1≤clock j g := by omega
    have sm := scale_step active
    have monot := Nat.log_monotone (b:=2) sm.le
    by_cases r : k=0
    · subst k
      simp only [exponent,NeZero.ne,↓reduceIte,tidy,ite_true,iterate,Nat.log2_eq_log_two] at *
      exact monot.trans (Nat.log_le_clog 2 g)
    · simpa only [exponent,show k+1≠0 by omega, r,ite_false,tidy,ite_true,
        show k≤clock j g by omega,Nat.log2_eq_log_two] using monot
  · simp only [exponent,show k+1≠0 by omega,ite_false,show ¬k+1≤clock j g by omega]
    exact Nat.zero_le _

def grid (j g : Nat) : Mesh g where
  depth := clock j g+1
  pos := Nat.zero_lt_succ _
  cell := fun k x => box g (2^exponent j g k) x
  valid := fun _ _ xg => box_valid (Nat.two_pow_pos _) xg
  inside := fun _ _ xg => (box_has (Nat.two_pow_pos _)).2 ⟨xg,rfl⟩
  const := by
    intro k x y _ hy
    have eq := ((box_has (Nat.two_pow_pos _)).1 hy).2
    simp only [box,eq]
  root := by
    intro x xg
    have cap := Nat.le_pow_clog (by decide : 1<2) g
    have small := Nat.div_eq_of_lt (xg.trans_le cap)
    simp [exponent,box,small,Nat.min_eq_left cap]
  nested := fun k _ xg=>box_nested xg (exponent_down _ _ k)
  last := by
    intro x xg
    have eq : exponent j g (clock j g+1)=0 := by simp [exponent]
    simp [eq,box,Nat.min_eq_right (by omega : x+1≤g)]

theorem grid_blocks (j g k : Nat) : ((grid j g).blocks k).card ≤ g/(2^exponent j g k)+1 := by
  let w := 2^exponent j g k
  let Q : Nat → Band := fun i => ⟨i*w,min g ((i+1)*w)⟩
  have under : (grid j g).blocks k ⊆ (range (g/w+1)).image Q := by
    intro B bm
    obtain ⟨x,xm,rfl⟩ := mem_image.1 bm
    refine mem_image.2 ⟨x/w,mem_range.2 ?_,rfl⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 xm).le)
  exact (card_le_card under).trans (card_image_le.trans_eq (card_range _))

theorem grid_width {j g k : Nat} (stage : k≤clock j g) (P : Band)
    (mem : P∈(grid j g).blocks k) : P.hi-P.lo≤ iterate (row j) k g := by
  obtain ⟨x,xm,rfl⟩ := mem_image.1 mem
  have live := mem_range.1 xm
  by_cases root : k=0
  · subst k
    rw [(grid j g).root x live]
    simp [iterate]
  · have pos : 0 < iterate (row j) k g := by
      cases k with
      | zero => contradiction
      | succ k => exact (show 0<cutoff by decide).trans_le (row_floor _ _)
    exact (box_width _ _ _).trans (by
      simpa only [exponent,root,ite_false,stage,ite_true] using Nat.log2_self_le (Nat.ne_of_gt pos))

theorem grid_stage_budget (j g k : Nat) (stage : k<(grid j g).depth) :
    (∑P∈(grid j g).blocks k, ((grid j g).children k P).card *
      row j ((grid j g).children k P).card) ≤ 64*g := by
  let G := grid j g
  change k<clock j g+1 at stage
  have current := G.stage_by_max (k:=k) (row j) (row_mono j) (grid_width (by omega : k≤clock j g))
  by_cases live : k<clock j g
  · let next := iterate (row j) (k+1) g
    let w := 2^Nat.log2 next
    have wpos : 0<w := Nat.two_pow_pos _
    have npos : 0<next := (by decide : 0<cutoff).trans_le (row_floor _ _)
    have wg : w≤g := (Nat.log2_self_le (Nat.ne_of_gt npos)).trans (scale_le_input _ (by omega))
    have ns : next≤2*w := by
      have cap := Nat.lt_log2_self (n:=next)
      rw [pow_succ] at cap
      dsimp [w]
      omega
    have total : (G.blocks (k+1)).card ≤ g/w+1 := by
      simpa only [G,exponent,show k+1≠0 by omega, ite_false,show k+1≤clock j g by omega,ite_true,w,next]
        using grid_blocks j g (k+1)
    have bill := Nat.mul_le_mul total ns
    have mass := Nat.div_mul_le_self g w
    have e : (g/w+1)*(2*w)=2*(g/w*w)+2*w := by ring
    rw [e] at bill
    exact current.trans (by change (G.blocks (k+1)).card*next≤64*g; omega)
  · have stop : k=clock j g := by omega
    have small := (clock_galois (j:=j) (x:=g) (t:=k)).1 (by omega)
    have flat := row_at_floor j _ small
    have count : (G.blocks (k+1)).card≤g := by
      exact card_image_le.trans_eq (card_range _)
    rw [flat] at current
    exact current.trans (by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ count)

#print axioms grid
#print axioms grid_stage_budget
end
end SplayLaminar
