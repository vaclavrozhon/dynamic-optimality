import Splay.ExtentStep

/-! An initial whole-spine snapshot with individual expiration on FAR. The
lag theorem charges an occurrence to a genuine future pair of its donor's
previous path, even when arbitrary later admissions interleave. -/
namespace DequeSplay.Trace
open Forest

def Follow (H : Trace) (u t x : Nat) : Prop :=
  x∈(H.atTime u).roots ∧ ∀s, u≤s → s<t → ¬(H.op s).Far x

noncomputable def cutPairs (H : Trace) (u t : Nat) : List (Nat×Nat) := by
  classical exact if u≤t then (H.pairs t).filter (fun p=>decide (H.Follow u t p.1 ∧ H.Follow u t p.2)) else []

noncomputable def cutCost (H : Trace) (u : Nat) : Nat :=
  ((List.range H.n).map (fun t=>(H.cutPairs u t).length)).sum

theorem mem_cutPairs {H : Trace} {u t p z} :
    (p,z)∈H.cutPairs u t ↔ u≤t ∧ H.Capture t p z ∧ H.Follow u t p ∧ H.Follow u t z := by
  classical by_cases left : u≤t <;> simp [cutPairs,left,Capture]

/-- A still unrefreshed visible old key to the right of a visible
survivor could not have been hidden at the earlier cut. -/
theorem earlier_visible (H : Trace) {u t a z} (time : u≤t) (v : t≤H.n)
    (early : t≤a) (az : a<z) (small : a∈(H.atTime u).roots)
    (live : z∈(H.atTime u).labels) (far : ∀s,u≤s→s<t→¬(H.op s).Far z)
    (visible : z∈(H.atTime t).roots) : z∈(H.atTime u).roots := by
  apply Classical.byContradiction; intro hidden
  obtain ⟨p,K,own,child,edge⟩ := (H.atTime u).parent_of_hidden live hidden
  have lo := owner_after_visible (H.ordered u (by omega)) small az own (root_mem child)
  have endEdge := interval_induction (P:=fun s=>(p,z)∈(H.atTime s).edges) time edge
    (fun s us st m=>(H.step s (by omega)).keep_edge m (by omega) (far s us st))
  obtain ⟨K',held,member⟩ := edge_owner endEdge
  exact root_not_below (H.ordered t v) held (root_mem member) visible

/-- All intervening actual path roots still belong to the snapshot.
Their old tags are unchanged whenever the enclosing keys are followed. -/
theorem follow_between (H : Trace) {u t a x b} (time : u≤t) (v : t≤H.n)
    (ax : a<x) (xb : x<b) (small : H.Follow u t a) (large : H.Follow u t b)
    (ar : a∈(H.atTime t).roots) (xr : x∈(H.atTime t).roots) (br : b∈(H.atTime t).roots) :
    H.Follow u t x := by
  have early := H.live_before_death v (root_mem ar)
  have live := H.between_cut time v early ax xb (root_mem small.1) (root_mem large.1) (root_mem xr)
  have no : ∀s,u≤s→s<t→¬(H.op s).Far x := by
    intro s lo hi hit
    have global := (H.step s (by omega)).root_after (Or.inr hit)
    obtain ⟨f,start,stop,new⟩ := H.global_witness (by omega : s+1≤t) v global (by omega) xb br
    exact large.2 f (by omega) stop new
  exact ⟨H.earlier_visible time v early ax small.1 live no xr,no⟩

/-- Each real earlier acquisition or visit by the same donor after the
receipt's stamp is paid by both endpoints in the literal cut snapshot. -/
theorem lag_pair_of_visit {H : Trace} (e : H.Receipt) {u} (old : e.date<u)
    (later : u<e.acquire) (owner : e.donor∈(H.atTime u).roots) :
    (e.donor,e.target)∈H.cutPairs u e.acquire := by
  have before := e.before; have valid := e.valid
  have xy := e.target_after
  obtain ⟨pr,zr,_,_⟩ := (H.capture_path e.pair).interior (H.ordered e.acquire (by omega))
  obtain ⟨prior,event,noNew⟩ := e.tagOnCapture
  have global := (H.step e.date (by omega)).root_after event
  have live := H.survives_until (by omega : e.date+1≤u) (by omega) (global_live global) (by omega)
  have noZ : ∀s,u≤s→s<e.acquire→¬(H.op s).Far e.target :=
    fun s lo stop hit=>noNew s (by omega) stop (.inr hit)
  have zearly := H.earlier_visible (by omega : u≤e.acquire) (by omega) (Nat.le_of_lt before) xy owner live noZ zr
  refine mem_cutPairs.mpr ⟨by omega,e.pair,⟨owner,?_⟩,⟨zearly,noZ⟩⟩
  intro s lu sv refreshed
  have pglobal := (H.step s (by omega)).root_after (Or.inr refreshed)
  obtain ⟨f,prior,stop,found⟩ := H.global_witness (by omega : s+1≤e.acquire) (by omega) pglobal
    (by omega) xy zr
  exact noZ f (by omega) stop found

theorem lag_pair_paid {H : Trace} (e : H.Receipt) {u z} (old : e.date<u)
    (later : u<e.acquire) (other : H.Capture u e.donor z) :
    (e.donor,e.target)∈H.cutPairs u e.acquire :=
  lag_pair_of_visit e old later ((H.capture_path other).interior
    (H.ordered u (by have := e.before; have := e.valid; omega))).1

end DequeSplay.Trace

