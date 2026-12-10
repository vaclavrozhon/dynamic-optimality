module
public import SplayLaminar.Binary
public import SplayLaminar.Tariff
import Mathlib.Tactic

/-! Induction for the complete finite two-pass route. Its inputs are
stated as subscene data plus the two aggregate applications of the
virgin-span inequality. It uses the concrete mesh, including its final
shortened parent, for the full arity calculation. -/
@[expose] public section
namespace SplayLaminar
open Finset
noncomputable section

def Mesh.total {g : Nat} (M : Mesh g) {α : Type*} [AddCommMonoid α]
    (v : Nat → Band → α) : α := ∑k∈range M.depth, ∑P∈M.blocks k, v k P

theorem Mesh.total_le {g : Nat} (M : Mesh g) {α : Type*} [AddCommMonoid α]
    [PartialOrder α] [AddLeftMono α] {a b : Nat→Band→α}
    (h : ∀k<M.depth, ∀P∈M.blocks k, a k P≤b k P) : M.total a≤M.total b :=
  sum_le_sum (fun k km=>sum_le_sum (h k (mem_range.1 km)))

/-- The cost, probes, partner count and visit count of each subscene
are its actual counts in its assigned piece. -/
structure Bundle {I : Accounts} (M : Mesh I.labels) (b : Nat) (eligible : Accounts→Prop) where
  child : Nat → Band → Accounts
  in_family : ∀k<M.depth,∀P∈M.blocks k, eligible (child k P)
  labels : ∀k<M.depth,∀P∈M.blocks k,(child k P).labels=(M.children k P).card
  partners : M.total (fun k P=>(child k P).partners)≤I.partners
  volume : M.total (fun k P=>(child k P).volume)≤I.volume
  direct : ∀e, Fringe b e I.probes I.partners I.volume (4*I.labels*M.depth)
    (M.total (fun k P=>(child k P).probes))
  expand : ∀e, Fringe b e (M.total (fun k P=>(child k P).cost)) I.partners
    I.volume (I.labels*M.depth) I.cost

def BaseExponent (b j : Nat) := 1+(j+1)*(2*b+9)

def HasBundles (eligible : Accounts→Prop) (b : Nat) : Prop :=
  (∀I, eligible I → I.cost≤I.labels*I.probes) ∧
  (∀I, eligible I → Nonempty (Bundle (binaryGrid I.labels) b eligible)) ∧
  (∀j I, eligible I → Nonempty (Bundle (grid j I.labels) b eligible))

set_option maxHeartbeats 1500000 in
private theorem aggregate {I : Accounts} (j b s e : Nat) {eligible : Accounts→Prop}
    (B : Bundle (grid j I.labels) b eligible)
    (old : ∀Y,eligible Y → ∀u,Tariff s u (row j Y.labels) Y) :
    let G := grid j I.labels
    ((G.total (fun k P=>(B.child k P).cost):Nat):ℚ) ≤
      powFee s*((G.total (fun k P=>(B.child k P).probes):Nat)+I.partners)+err e*I.volume+
      powFee s*(64*I.labels*G.depth)*(1+e+s) := by
  let G := grid j I.labels
  let C := powFee s
  let t : ℚ := 1+e+s
  let X := B.child
  have cells : G.total (fun k P=>(X k P).labels*row j (X k P).labels)≤64*I.labels*G.depth := by
    unfold Mesh.total
    calc
      _ ≤ ∑k∈range G.depth,64*I.labels := sum_le_sum (fun k km=>by
        have d := mem_range.1 km
        have eq := Finset.sum_congr (s₁:=G.blocks k) rfl (fun P hp =>
          congrArg (fun n=>n*row j n) (B.labels k d P hp))
        exact eq.le.trans (grid_stage_budget j I.labels k d))
      _ = _ := by simp [Nat.mul_comm]
  have step (k : Nat) (kd : k<G.depth) (P : Band) (hp : P∈G.blocks k) :
      ((X k P).cost:ℚ) ≤ C*((X k P).probes+(X k P).partners)+err e*(X k P).volume+
        C*((X k P).labels*row j (X k P).labels)*t :=
    old _ (B.in_family k kd P hp) e
  have sumrow := G.total_le step
  have loc : ((G.total (fun k P=>(X k P).cost):Nat):ℚ) ≤
      C*(((G.total (fun k P=>(X k P).probes):Nat):ℚ)+((G.total (fun k P=>(X k P).partners):Nat):ℚ))+
      err e*((G.total (fun k P=>(X k P).volume):Nat):ℚ)+
      C*((G.total (fun k P=>(X k P).labels*row j (X k P).labels):Nat):ℚ)*t := by
    simpa only [Mesh.total,Nat.cast_sum,Nat.cast_mul,Finset.sum_add_distrib,
      Finset.mul_sum,Finset.sum_mul,mul_add] using sumrow
  have part : ((G.total (fun k P=>(X k P).partners):Nat):ℚ)≤I.partners := by exact_mod_cast B.partners
  have vol : ((G.total (fun k P=>(X k P).volume):Nat):ℚ)≤I.volume := by exact_mod_cast B.volume
  have ar : ((G.total (fun k P=>(X k P).labels*row j (X k P).labels):Nat):ℚ)≤64*I.labels*G.depth := by
    exact_mod_cast cells
  have pos : 0≤C := (by decide : (0:ℚ)≤1).trans (fee_ge _)
  have tq : 0≤t := by dsimp [t];positivity
  have er : 0≤err e := by positivity
  exact loc.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right part _) pos)
      (mul_le_mul_of_nonneg_left vol er))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ar pos) tq))

set_option maxHeartbeats 1500000 in
theorem layered (eligible : Accounts→Prop) (b : Nat) (system : HasBundles eligible b) :
    ∀j I, eligible I → ∀e, Tariff (BaseExponent b j) e (row j I.labels) I := by
  obtain ⟨trivial,binary,more⟩ := system
  intro j
  induction j with
  | zero =>
    intro I h e
    obtain ⟨B⟩ := binary I h
    let G := binaryGrid I.labels
    let X := B.child
    have few : G.total (fun k P=>(X k P).cost)≤2*G.total (fun k P=>(X k P).probes) := by
      have localEach (k : Nat) (d : k<G.depth) (P : Band) (hp : P∈G.blocks k) :
          (X k P).cost≤2*(X k P).probes := by
        have cap := (B.labels k d P hp).le.trans (binary_children I.labels k P)
        exact (trivial _ (B.in_family k d P hp)).trans (Nat.mul_le_mul_right _ cap)
      simpa only [Mesh.total,Finset.mul_sum] using G.total_le localEach
    have small : ((G.total (fun k P=>(X k P).cost):Nat):ℚ)≤2*((G.total (fun k P=>(X k P).probes):Nat):ℚ) := by
      exact_mod_cast few
    have cap : G.depth≤2*row 0 I.labels := (binary_depth_scale I.labels).trans (by omega)
    let q := G.total (fun k P=>(X k P).probes)
    let z := G.total (fun k P=>(X k P).cost)
    have middle : (z:ℚ) ≤ powFee 1*((q:ℚ)+I.partners)+err (e+b+2)*I.volume+
         powFee 1*(64*I.labels*G.depth)*(1+(e+b+2)+1) := by
      change (z:ℚ) ≤ 2*(q:ℚ) at small
      change (z:ℚ) ≤ (2:ℚ)*((q:ℚ)+I.partners)+_+_
      have non1 : (0:ℚ)≤err (e+b+2)*I.volume := by positivity
      have non2 : (0:ℚ)≤ (2:ℚ)*(64*I.labels*G.depth)*(1+(e+b+2 : Nat)+1) := by positivity
      have non3 : (0:ℚ)≤I.partners := by positivity
      norm_num [powFee] at non2 ⊢
      push_cast at non2
      linarith
    have ans := two_pass I b 1 e (row 0 I.labels) G.depth q z cap (B.direct _) middle (B.expand _)
    have eq : BaseExponent b 0=1+2*b+9 := by unfold BaseExponent;ring
    rw [eq]
    exact ans
  | succ j ih =>
    intro I h e
    obtain ⟨B⟩ := more j I h
    have dep : (grid j I.labels).depth≤2*row (j+1) I.labels := by
      change clock j I.labels+1≤2*row (j+1) I.labels
      rw [row_succ]
      have f := le_max_left cutoff (clock j I.labels)
      have g := le_max_right cutoff (clock j I.labels)
      change 64≤_ at f
      omega
    have eq : BaseExponent b (j+1)=BaseExponent b j+2*b+9 := by unfold BaseExponent;ring
    rw [eq]
    exact two_pass I b _ e _ _ _ _ dep (B.direct _)
      (by simpa only [Nat.cast_add,Nat.cast_ofNat] using aggregate j b (BaseExponent b j) (e+b+2) B ih) (B.expand _)

#print axioms layered
end
end SplayLaminar
