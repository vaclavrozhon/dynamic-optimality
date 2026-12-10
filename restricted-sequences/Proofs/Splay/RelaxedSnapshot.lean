import Splay.RelaxedExtent
import Splay.RelaxedHistory
import Splay.RelaxedInterval
import Splay.ScalarLinear

namespace DequeSplay.Relaxed.Trace
open Forest Finset ScalarMatching
variable {q : Nat}
noncomputable section
def Follow (H : Trace q) (u t x : Nat) : Prop :=
  x∈(H.atTime u).roots ∧ ∀s, u≤s → s<t → ¬(H.op s).Far x

noncomputable def cutPairs (H : Trace q) (u t : Nat) : List (Nat×Nat) := by
  classical exact if u≤t then (H.pairs t).filter (fun p=>decide (H.Follow u t p.1 ∧ H.Follow u t p.2)) else []

noncomputable def cutCost (H : Trace q) (u : Nat) : Nat :=
  ((List.range H.n).map (fun t=>(H.cutPairs u t).length)).sum

theorem mem_cutPairs {H : Trace q} {u t p z} :
    (p,z)∈H.cutPairs u t ↔ u≤t ∧ H.Capture t p z ∧ H.Follow u t p ∧ H.Follow u t z := by
  classical by_cases left : u≤t <;> simp [cutPairs,left,Capture]

private theorem smaller_root {s : Forest} {x : Nat} (o : s.Ordered) (h : x∈s.labels) :
    ∃y∈s.roots,y≤x := by
  cases s with
  | nil => simp [labels] at h
  | cons y C r =>
    refine ⟨y,by simp [roots],?_⟩
    rcases List.mem_cons.mp h with rfl|m
    · exact le_rfl
    · exact (List.pairwise_cons.mp o).1 _ m |>.le

theorem earlier_visible (H : Trace q) {u t a z} (time : u≤t) (v : t≤H.n)
    (early : t≤a) (az : a<z) (small : a∈(H.atTime u).roots)
    (live : z∈(H.atTime u).labels) (far : ∀s,u≤s→s<t→¬(H.op s).Far z)
    (visible : z∈(H.atTime t).roots) : z∈(H.atTime u).roots := by
  have walk := interval_induction
    (P:=fun i=>(H.atTime i).Reaches z a → (H.atTime u).Reaches z a)
    time (fun h=>h) (fun i ui it prev now=>prev <| (H.step i (by omega)).extent_step
        (H.ordered i (by omega)) (H.survives_until ui (by omega) live (by omega)) (far i ui it) now)
  obtain ⟨w,mem,le⟩:=smaller_root (H.ordered t v) (H.survives_until time v (root_mem small) early)
  exact outer_visible (H.ordered u (by omega)) small az (walk (.inl ⟨visible,w,mem,le⟩))

/-- All intervening actual path roots still belong to the snapshot.
Their old tags are unchanged whenever the enclosing keys are followed. -/
theorem follow_between (H : Trace q) {u t a x b} (time : u≤t) (v : t≤H.n)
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

abbrev initialKeys (H : Trace q) (u : Nat) := (H.atTime u).roots

def keyAt (H : Trace q) (u : Nat) (i : Fin (H.initialKeys u).length) := (H.initialKeys u)[i.val]
def keyIndex (H : Trace q) (u x : Nat) (m : x∈H.initialKeys u) : Fin (H.initialKeys u).length :=
  ⟨(H.initialKeys u).idxOf x,List.idxOf_lt_length_iff.mpr m⟩

@[simp] theorem at_index {H : Trace q} {u x : Nat} (m : x∈H.initialKeys u) :
    H.keyAt u (H.keyIndex u x m)=x := by simp [keyAt,keyIndex]

theorem key_strict (H : Trace q) (u : Nat) (v : u≤H.n) : StrictMono (H.keyAt u) := by
  intro i j lt
  exact (roots_ordered (H.ordered _ v)).rel_getElem_of_lt i.isLt j.isLt lt

def snapshotField (H : Trace q) (u : Nat) (valid : u≤H.n) : Field (H.initialKeys u).length where
  coord := H.keyAt u
  sorted := (H.key_strict u valid).monotone
  seen t j a := let x:=H.keyAt u j
    x≤a ∨ t<u ∨ (t≤H.n ∧ H.Follow u t x ∧ (H.atTime t).Reaches x a)
  upper := by
    intro t j a b ab h
    rcases h with h|h|⟨v,fol,reach⟩
    · exact .inl (h.trans ab)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨v,fol,reach.mono ab⟩)
  later := by
    intro t j a h
    rcases h with h|h|⟨val,fol,reach⟩
    · exact .inl h
    · exact .inr (.inl (by omega))
    · by_cases early : t<u
      · exact .inr (.inl early)
      have ux : u≤t := by omega
      have age := H.live_before_death val reach.key
      have alive := H.survives_until ux (by omega) (root_mem fol.1) (by omega)
      have prev : H.Follow u t (H.keyAt u j) := ⟨fol.1,fun s us st=>fol.2 s us (by omega)⟩
      have none := fol.2 t ux (by omega)
      exact .inr (.inr ⟨by omega,prev,(H.step t (by omega)).extent_step (H.ordered _ (by omega)) alive none reach⟩)

end
end DequeSplay.Relaxed.Trace
