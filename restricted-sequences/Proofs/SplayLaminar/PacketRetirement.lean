import SplayLaminar.PacketNearHolder
import SplayLaminar.CappedPhysicalHolder

/-! A selected key whose lower holder is a different-color unselected key
carries one token. Native near matches cannot create this liability. A
far row creates at most its genuine cross-color resets. -/
namespace SplayLaminar.Packet.Retirement
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.RightCompiler SplayLaminar.Arm.Capped
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable

def liable (f : Nat→Nat) (S : Finset Nat) (e : Edge) : Prop :=
  e.1∈S ∧ ∃p,e.2=some p ∧ p∉S ∧ f p≠f e.1

def mass (f : Nat→Nat) (S : Finset Nat) (E : Multiset Edge) :=
  (E.filter (liable f S)).card

@[simp] theorem mass_zero (f : Nat→Nat) (S : Finset Nat) : mass f S 0=0 := by simp [mass]
@[simp] theorem mass_add (f : Nat→Nat) (S : Finset Nat) (A B : Multiset Edge) :
    mass f S (A+B)=mass f S A+mass f S B := by simp [mass]
@[simp] theorem mass_single (f : Nat→Nat) (S : Finset Nat) (e : Edge) :
    mass f S {e}=(if liable f S e then 1 else 0) := by
  by_cases ok:liable f S e <;> simp [mass,Multiset.filter_singleton,ok]
@[simp] theorem mass_cons (f : Nat→Nat) (S : Finset Nat) (e : Edge) (A : Multiset Edge) :
    mass f S (e ::ₘ A)=(if liable f S e then 1 else 0)+mass f S A := by
  rw [←Multiset.singleton_add,mass_add,mass_single]
@[simp] theorem bottom (f : Nat→Nat) (S : Finset Nat) (y : Nat) :
    ¬liable f S (y,none) := by simp [liable]

private theorem released_bottom (f : Nat→Nat) (S : Finset Nat) (t : Tree) :
    mass f S (rootEdges none t)=0 := by
  induction t with
  | nil=>rfl
  | node x l r il ir=>simp [rootEdges,il]

private theorem prior_bottom (f : Nat→Nat) (S : Finset Nat) (m : NearMatch) :
    mass f S (priorCapture none m)=0 := by
  induction m with
  | source x r=>rfl
  | single a A m ih=>exact ih
  | pair b B a A m ih=>simp [priorCapture,ih]

theorem captured_no_debt (f : Nat→Nat) (S : Finset Nat) (m : NearMatch)
    (chosen : ∀y p,(y,some p)∈captured m → f p≠f y → p∈S) :
    mass f S (captured m)=0 := by
  apply Multiset.card_eq_zero.mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro e hit
  obtain ⟨inside,_,p,owner,unselected,diff⟩:=Multiset.mem_filter.1 hit
  rcases e with ⟨y,d⟩
  change d=some p at owner
  subst d
  exact unselected (chosen y p inside diff)

/-- The drop at the actual minimum splice counts every selected child
that had this particular unselected, different-color holder. -/
theorem near (f : Nat→Nat) (S : Finset Nat) (m : NearMatch)
    (chosen : ∀y p,(y,some p)∈captured m → f p≠f y → p∈S) :
    mass f S (holders none m.after)+mass f S (released m (some m.sourceName)) =
      mass f S (holders none m.before) := by
  have snap:=congrArg (mass f S) (near_replace m none)
  simpa [released,released_bottom,prior_bottom,captured_no_debt f S m chosen] using snap.symm

theorem passive (f : Nat→Nat) (S : Finset Nat) (m : NearMatch) (zero:m.pairs=0) :
    mass f S (holders none m.after)+mass f S (released m (some m.sourceName)) =
      mass f S (holders none m.before) :=
  near f S m (by intro y p h;rw [(passive_captures m zero).1] at h;simpa using h)

theorem far_fresh (f : Nat→Nat) (S : Finset Nat) (m : Matching) (p : Option Nat) :
    mass f S (newEdges p m)≤resets f (p.map f) m := by
  induction m generalizing p with
  | done t=>simp [newEdges,resets]
  | single x X m ih=>simpa [newEdges,resets] using ih (some x)
  | pair a A b B m ih=>
    have tail:=ih (some b)
    simp only [newEdges,mass_add,mass_single,resets,Option.map_some] at *
    by_cases paid:liable f S (b,p)
    · have original:=paid
      obtain ⟨_,h,owner,_,diff⟩:=original
      change p=some h at owner
      subst p
      simp [paid,diff] at *
      omega
    · simp [paid]
      omega

theorem far (f : Nat→Nat) (S : Finset Nat) (m : Matching) :
    mass f S (holders none m.after) ≤ mass f S (holders none m.before)+resets f none m := by
  have snap:=congrArg (mass f S) (replace_holders m none)
  simp only [mass_add] at snap
  have bound:=far_fresh f S m none
  simp only [Option.map_none] at bound
  omega

private theorem subtree_start (f : Nat→Nat) (S : Finset Nat) (p : Option Nat) (t : Tree) :
    mass f S (holders p t) ≤ (t.inorder.filter (·∈S)).length := by
  induction t generalizing p with
  | nil=>simp [holders,Tree.inorder]
  | node y l r il ir=>
    have left:=il p
    have right:=ir (some y)
    simp only [holders,mass_add,mass_single,Tree.inorder,List.filter_append,List.length_append]
    by_cases present:y∈S
    · simp [present];split <;> omega
    · have zero:¬liable f S (y,p):=fun h=>present h.1
      simp [present,zero];omega

theorem start (f : Nat→Nat) (S : Finset Nat) (t : Tree) (ord:t.Ordered) :
    mass f S (holders none t)≤S.card := by
  apply (subtree_start f S none t).trans
  have unique:=ord.imp (fun h=>Nat.ne_of_lt h)
  rw [←List.toFinset_card_of_nodup (unique.filter _)]
  exact card_le_card (by intro y h;exact of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 h)).2)

end
end SplayLaminar.Packet.Retirement
#print axioms SplayLaminar.Packet.Retirement.near
#print axioms SplayLaminar.Packet.Retirement.far
