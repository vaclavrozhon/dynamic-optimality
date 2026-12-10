import Splay.CompilerHistory
import SplayLaminar.PacketOwnerMoves
import SplayLaminar.PacketInitialForeign

namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.RightCompiler SplayLaminar.Arm.Capped
open SplayTraversal.Fringe
noncomputable section

inductive Tag where
  | free
  | internal
  | external (owner : Nat)
  deriving DecidableEq, Repr

def tag (f : Nat→Nat) (y : Nat) : Option Nat → Tag
  | none=>.free
  | some p=>if f p=f y then .internal else .external p

private theorem old_external_reset (f : Nat→Nat) (m : Matching) (p : Option Nat)
    {y a : Nat} (seen:(y,some a)∈oldEdges m) (different:f a≠f y) :
    y∈Retirement.resetList f (p.map f) m := by
  induction m generalizing p with
  | done _=>simp [oldEdges] at seen
  | single a A m ih=>simpa [Retirement.resetList] using ih (some a) seen
  | pair a A b B m ih=>
    simp only [oldEdges,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,Option.some.injEq] at seen
    rcases seen with ⟨rfl,rfl⟩|rest
    · simp [Retirement.resetList,different]
    · have h:=ih (some b) rest
      simp only [Retirement.resetList]
      split <;> simp_all

private theorem new_free_reset (f : Nat→Nat) (m : Matching) (p : Option Nat) {y : Nat}
    (seen:(y,none)∈newEdges p m) : y∈Retirement.resetList f (p.map f) m := by
  induction m generalizing p with
  | done _=>simp [newEdges] at seen
  | single a A m ih=>simpa [Retirement.resetList] using ih (some a) seen
  | pair a A b B m ih=>
    simp only [newEdges,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at seen
    rcases seen with ⟨rfl,rfl⟩|rest
    · simp [Retirement.resetList]
    · have h:=ih (some b) rest
      simp only [Retirement.resetList]
      split <;> simp_all

private theorem old_are_real (m : Matching) (y : Nat) : (y,none)∉oldEdges m := by
  induction m with
  | done _=>simp [oldEdges]
  | single _ _ _ ih=>simpa [oldEdges] using ih
  | pair _ _ _ _ _ ih=>simp [oldEdges,ih]

theorem no_reset_tag (f : Nat→Nat) (m : Matching) (ord:m.before.Ordered) (p : Option Nat)
    {y : Nat} {a b : Option Nat} (prior:(y,a)∈holders p m.before) (later:(y,b)∈holders p m.after)
    (unreset:y∉Retirement.resetList f (p.map f) m) : tag f y a=tag f y b := by
  by_cases same:a=b
  · rw [same]
  have post:m.after.Ordered:=by
    change m.after.inorder.Pairwise (·<·)
    rw [m.after_keys]
    exact ord
  have invoice:=replace_holders m p
  have old:(y,a)∈oldEdges m:=by
    have h:(y,a)∈holders p m.before+newEdges p m:=by simp [prior]
    rw [invoice,Multiset.mem_add] at h
    exact h.resolve_left (fun stale=>same (holder_unique post stale later))
  have new:(y,b)∈newEdges p m:=by
    have h:(y,b)∈holders p m.after+oldEdges m:=by simp [later]
    rw [←invoice,Multiset.mem_add] at h
    exact h.resolve_left (fun stale=>same (holder_unique ord prior stale))
  cases a with
  | none=>exact ((old_are_real m y) old).elim
  | some a=>
    have agree:f a=f y:=by
      by_contra d
      exact unreset (old_external_reset f m p old d)
    cases b with
    | none=>exact (unreset (new_free_reset f m p new)).elim
    | some b=>
      have sameB:f b=f y:=by
        by_contra d
        exact unreset (Retirement.new_foreign_reset f m p new d)
      simp [tag,agree,sameB]

theorem near_tag_cases (f : Nat→Nat) (m : NearMatch) (ord:m.before.Ordered)
    {y : Nat} (ym:y∈m.after.inorder) {a b : Option Nat} (prior:(y,a)∈holders none m.before)
    (later:(y,b)∈holders none m.after) :
    tag f y a=tag f y b ∨
    (a=some m.sourceName ∧ b=none) ∨
    (a=none ∧ (y,b)∈captured m) := by
  rcases near_owner_cases m ord none ym prior later with same|released|paid
  · exact .inl (congrArg (tag f y) same)
  · exact .inr (.inl released)
  · exact .inr (.inr paid)

#print axioms no_reset_tag
#print axioms near_tag_cases
end
end SplayLaminar.Packet
