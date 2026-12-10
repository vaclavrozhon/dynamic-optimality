import SplayLaminar.PacketInitialForeign

namespace SplayLaminar.Packet.Retirement
open BinaryTree DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.StaticPath
open DequeSplay.RightCompiler SplayLaminar.Arm.Capped Finset
noncomputable section

/-- States may have completely different query rows and exterior contacts
before the terminal date. The only event exclusions concern y itself. -/
theorem edge_initial_before {n : Nat} (state : Fin (n+1)→Tree) {y p : Nat}
    (t : Fin (n+1)) (current : (y,some p)∈holders none (state t))
    (back : ∀i : Fin n,i.succ≤t → (y,some p)∈holders none (state i.succ) →
      (y,some p)∈holders none (state i.castSucc)) :
    ∀u≤t,(y,some p)∈holders none (state u) := by
  have past : Antitone (fun i=>i≤t ∧ (y,some p)∈holders none (state i)) := by
    apply Fin.antitone_iff_succ_le.2
    intro i after
    exact ⟨(show i.castSucc≤ i.succ from Nat.le_succ _).trans after.1,back i after.1 after.2⟩
  intro u ut
  exact (past ut ⟨le_rfl,current⟩).2

/-- The hypotheses are local to one target, up to the date of its first
cross. There is no requirement to precommit all eventual selected keys. -/
inductive QuietFor (f : Nat→Nat) (y : Nat) : Tree→Tree→Prop
  | idle (t : Tree) : QuietFor f y t t
  | clip {T : BinaryTree Nat} {lo hi x : Nat} (bst:T.IsBST) (ordered:lo≤x) :
    QuietFor f y (DequeSplay.StaticPath.clip lo hi T) (DequeSplay.StaticPath.clip x hi T)
  | near (m : NearMatch) (untouched : ∀p,f p≠f y → (y,some p)∉captured m) :
    QuietFor f y m.before m.after
  | far (m : Matching) (unused : y∉resetList f none m) :
    QuietFor f y m.before m.after

theorem QuietFor.previous {f y p t u} (quiet : QuietFor f y t u) (other:f p≠f y)
    (post:(y,some p)∈holders none u) : (y,some p)∈holders none t := by
  cases quiet with
  | idle=>exact post
  | clip bst ord=>exact unselected_clip bst ord post
  | near m clean=>exact no_prior_cross m (clean p other) post
  | far m clean=>exact no_reissue m clean other post

theorem foreign_through {n : Nat} (state : Fin (n+1)→Tree) {f y p}
    (t : Fin (n+1)) (current : (y,some p)∈holders none (state t))
    (other:f p≠f y) (clean : ∀i : Fin n,i.succ≤t → QuietFor f y (state i.castSucc) (state i.succ)) :
    ∀u≤t,(y,some p)∈holders none (state u) :=
  edge_initial_before state t current (fun i before=>(clean i before).previous other)

/-- Distinct near dates cannot release the same passive input color, even
if there were untouched numeric keys between its sampled occupants. -/
theorem release_date_unique {n : Nat} (f : Nat→Nat) (cut : Fin (n+1)→Nat)
    (clock : Monotone cut) (source : Fin n→Nat) (own : Fin n→Prop) (pool : Finset Nat)
    (advance : ∀i,own i→cut i.succ=source i+1)
    (separated : ∀i,own i→∀p∈pool,∀q∈pool,cut i.castSucc≤p→p<source i→source i<q→f p≠f q)
    {i j : Fin n} (oi : own i) (oj : own j) {p q : Nat}
    (inP:p∈pool) (inQ:q∈pool) (pi:cut i.castSucc≤p) (px:p<source i) (qj:cut j.castSucc≤q) (qx:q<source j)
    (eq:f p=f q) : i=j := by
  rcases lt_trichotomy i j with before|same|after
  · have h:=clock (show i.succ≤ j.castSucc from before)
    rw [advance i oi] at h
    exact (separated i oi p inP q inQ pi px (by omega) eq).elim
  · exact same
  · have h:=clock (show j.succ≤ i.castSucc from after)
    rw [advance j oj] at h
    exact (separated j oj q inQ p inP qj qx (by omega) eq.symm).elim

end
end SplayLaminar.Packet.Retirement
#print axioms SplayLaminar.Packet.Retirement.foreign_through
#print axioms SplayLaminar.Packet.Retirement.release_date_unique
