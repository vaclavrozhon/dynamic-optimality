import SplaySplit.PerturbedSweepInvoice
import SplaySplit.PerturbedQuiet

/-! Exact one-row extraction into the generalized typed sweep.
Source, interval contacts, tape and extra-key ownership refer to the
same physical Packing. An own row never invokes an ordinary after-tree. -/
namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical (visited visited_native)
open SplayLaminar.Packet (ownTape)
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

def farVisits : SweepRow hi l l' t u → List Nat
  | .far _ m => contacts m
  | _ => []

/-- Lower-partner geometry needs only actual path adjacency. The
classification into clipped pairs/singles remains in the exact tape. -/
def lowerAdjacent (y q : Nat) : SweepRow hi l l' t u → Prop
  | .own _ x T .. => Adjacent y q (visited T x)
  | _ => False

def positiveRows (r : SweepRow hi l l' t u) : Nat :=
  r.paidOwn + if r.farVisits = [] then 0 else 1

theorem own_eq (r : SweepRow hi l l' t u) : r.paidOwn = if r.source = none then 0 else 1 := by
  cases r <;> simp [paidOwn,source,ownMatch]

structure Original (r : SweepRow hi l l' t u) (T : BinaryTree Nat) (x : Nat)
    (p : Packing Nat) (active : Prop) : Prop where
  source : r.source = if active ∧ l ≤ x ∧ x ≤ hi then some x else none
  farVisits : r.farVisits = if active ∧ hi < x then hitsIn l hi T x else []
  pair : ∀ y q, r.lowerAdjacent y q → Adjacent y q (visited T x)
  data : ∀ m, r.ownMatch = some m → m.sourceName = x ∧ ownTape m = p.tape (x+1) hi
  extra : r.extraNames ⊆ p.extraKeys.toFinset

theorem from_query {x lo hi next : Nat} {T : BinaryTree Nat}
    (p : Packing Nat) (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T)
    (range : lo ≤ hi) (outside : (x < lo ∨ hi < x) → next = lo)
    (inside : lo ≤ x → x ≤ hi → next = x+1) (quiet : x < lo → hitsIn lo hi T x = []) :
    ∃ r : SweepRow hi lo next (clip lo hi T) (clip next hi (p.finish T x)),
      r.Original T x p True := by
  rcases lt_or_ge x lo with low | lower
  · have endEq := outside (.inl low)
    subst next
    have same := p.quiet_shape path bst has (.inl low) range (quiet low)
    have row : (SweepRow.idle lo (clip lo hi T) : SweepRow hi lo lo _ _).Original T x p True := by
      constructor
      · simp [source,ownMatch,low.not_ge]
      · simp [farVisits,show ¬hi < x by omega]
      · simp [lowerAdjacent]
      · simp [ownMatch]
      · simp [extraNames]
    rw [←same]
    exact ⟨_,row⟩
  · rcases lt_or_ge hi x with high | upper
    · have endEq := outside (.inr high)
      subst next
      obtain ⟨m,pre,post,_,names⟩ := p.genuine_tape_right path bst has high range
      have row : (SweepRow.far lo m : SweepRow hi lo lo _ _).Original T x p True := by
        constructor
        · simp [source,ownMatch,high.not_ge]
        · simp [farVisits,high,names]
        · simp [lowerAdjacent]
        · simp [ownMatch]
        · simp [extraNames]
      rw [←pre,←post]
      exact ⟨_,row⟩
    · obtain rfl := inside lower upper
      obtain ⟨m,pre,post,src,tape⟩ := p.actual_near path bst has upper
      let native : OwnWitness hi T x m := ⟨p,path,tape⟩
      let r := SweepRow.own lo x T m bst has lower upper src pre native
      have row : r.Original T x p True := by
        constructor
        · simp [r,source,ownMatch,src,lower,upper]
        · simp [r,farVisits,upper.not_gt]
        · exact fun _ _ h => h
        · intro q qm
          have same : m = q := Option.some.inj qm
          exact same ▸ ⟨src,tape⟩
        · exact Finset.inter_subset_right
      rw [←post]
      exact ⟨r,row⟩

theorem original_source {r : SweepRow hi l l' t u} {T : BinaryTree Nat} {x y : Nat}
    {p : Packing Nat} {active : Prop} (h : r.Original T x p active) (yes : r.source = some y) :
    x = y ∧ active ∧ l ≤ x ∧ x ≤ hi := by
  rw [h.source] at yes
  split at yes
  next cond => exact ⟨Option.some.inj yes,cond⟩
  next => contradiction

theorem original_contacts {r : SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat}
    {p : Packing Nat} {active : Prop} (h : r.Original T x p active)
    (path : p.frames = (descend T x).2) {m : NearMatch} (matchEq : r.ownMatch = some m)
    (bst : T.IsBST) (has : x ∈ T) : r.contactsAt = (hitsIn (x+1) hi T x).toFinset := by
  have tape := (h.data m matchEq).2
  have names : r.contactsAt = ((ownTape m).map Prod.fst).toFinset := by
    cases r <;> simp_all [ownMatch,contactsAt]
  rw [names,tape,p.tape_keys,path,hitsIn,visited_native bst has,List.filter_append]
  simp [rayKeys,inRange]

/-- The actual row owns every extra key in its original interval hits. -/
theorem original_extra {r : SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat}
    {p : Packing Nat} {active : Prop} (h : r.Original T x p active)
    (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T) :
    r.extraNames ⊆ (hitsIn l hi T x).toFinset ∩ p.extraKeys.toFinset := by
  intro y ym
  have extra := h.extra ym
  have contact := r.extra_contact ym
  cases found : r.ownMatch with
  | none => cases r <;> simp_all [extraNames,ownMatch]
  | some m =>
    have source : r.source = some x := by simp [SweepRow.source,found,(h.data m found).1]
    obtain ⟨_,_,lower,_⟩ := original_source h source
    rw [original_contacts h path found bst has] at contact
    obtain ⟨seen,range⟩ := List.mem_filter.mp (List.mem_toFinset.mp contact)
    have bounds : x+1 ≤ y ∧ y ≤ hi := by simpa [inRange] using range
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨seen,by simp [inRange]; omega⟩),extra⟩

theorem cash_row {r:SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat} {p : Packing Nat} {active : Prop}
    (h : r.Original T x p active) (path : p.frames = (descend T x).2) (bst:T.IsBST) (has:x∈T) :
    r.paidOwn+r.contactsAt.card+r.farVisits.length≤
      if active then (hitsIn l hi T x).length else 0 := by
  have source:=h.source
  have visits:=h.farVisits
  cases matchEq:r.ownMatch with
  | none =>
    have zero:r.contactsAt=∅:=by cases r <;> simp_all [ownMatch,contactsAt]
    have no:r.source=none:=by simp [SweepRow.source,matchEq]
    rw [own_eq,no,zero]
    by_cases present : active <;> by_cases right : hi<x <;> simp [visits,present,right]
  | some m =>
    have data:=h.data m matchEq
    have yes:r.source=some x:=by simp [SweepRow.source,matchEq,data.1]
    have p:active ∧ l≤x ∧ x≤hi:=by
      by_contra np
      simp [np,yes] at source
    rw [own_eq,yes,original_contacts h path matchEq bst has]
    simp only [reduceCtorEq,ite_false,visits,p.1,not_lt_of_ge p.2.2,and_false,
      ite_true,List.length_nil,Nat.add_zero]
    let V:=(hitsIn (x+1) hi T x).toFinset
    have nx:x∉V:=by simp [V,hitsIn,inRange]
    have subset: insert x V⊆(hitsIn l hi T x).toFinset:=by
      intro y ym
      rcases Finset.mem_insert.1 ym with rfl|ym
      · apply List.mem_toFinset.2
        apply List.mem_filter.2
        exact ⟨by simp [visited_native bst has],by simp [inRange,p.2]⟩
      · obtain ⟨on,interval⟩:=List.mem_filter.1 (List.mem_toFinset.1 ym)
        simp [inRange] at interval
        exact List.mem_toFinset.2 (List.mem_filter.2 ⟨on,by simp [inRange];omega⟩)
    have count:=(Finset.card_le_card subset).trans (List.toFinset_card_le (hitsIn l hi T x))
    rw [Finset.card_insert_of_notMem nx] at count
    dsimp only [V] at count
    omega
theorem positive_row {r:SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat} {p : Packing Nat} {active : Prop}
    (h : r.Original T x p active) (path : p.frames = (descend T x).2) (bst:T.IsBST) (has:x∈T) :
    r.positiveRows ≤ if active ∧ hitsIn l hi T x≠[] then 1 else 0 := by
  have used:=cash_row h path bst has
  have single:r.positiveRows≤1:=by
    cases r with
    | idle => simp [positiveRows,paidOwn,farVisits]
    | own => simp [positiveRows,paidOwn,farVisits]
    | far m => simp [positiveRows,paidOwn];split <;> omega
  split
  next => exact single
  next no =>
    have z:r.paidOwn+r.contactsAt.card+r.farVisits.length=0:=by
      by_cases ac:active
      · have nil:hitsIn l hi T x=[]:=by by_contra nn;exact no ⟨ac,nn⟩
        simpa [ac,nil] using used
      · simpa [ac] using used
    have e:r.farVisits=[]:=List.length_eq_zero_iff.1 (by omega)
    simp [positiveRows,e,show r.paidOwn=0 by omega]

theorem extraFee_le {r : SweepRow hi l l' t u} {T : BinaryTree Nat} {x : Nat}
    {p : Packing Nat} {active : Prop} (h : r.Original T x p active)
    (path : p.frames = (descend T x).2) (bst : T.IsBST) (has : x ∈ T) :
    r.extraFee ≤ ((hitsIn l hi T x).toFinset ∩ p.extraKeys.toFinset).card :=
  Finset.card_le_card (original_extra h path bst has)

theorem source_step (r : SweepRow hi l l' t u) :
    (r.source=none ∧ l'=l) ∨ ∃x,r.source=some x ∧ l≤x ∧ l'=x+1 := by
  cases r with
  | idle => exact .inl ⟨rfl,rfl⟩
  | far => exact .inl ⟨rfl,rfl⟩
  | own x T m bst has lx xh sx st tp =>
    exact .inr ⟨x,by simp [source,ownMatch,sx],lx,rfl⟩

theorem exterior_mate (r : SweepRow hi l l' t u) (S : Finset Nat) {y}
    (served : y∈r.lowExterior S) :
    y∈S ∧ ∃x,r.source=some x ∧ l≤x ∧ ∃q,q<l ∧ r.lowerAdjacent y q := by
  cases r with
  | idle => simp [lowExterior] at served
  | far => simp [lowExterior] at served
  | own x T m bst has lx xh sx st tp =>
    obtain ⟨sel,q,ql,_,mat⟩:=mem_filter.1 served
    exact ⟨(mem_filter.1 sel).1,x,by simp [source,ownMatch,sx],lx,q,ql,mat⟩
end SweepRow

namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)
theorem floor_origin (i : Fin (n+1)) :
    (∀j : Fin n,j.val< i.val→(H.step j).source=none) ∨
    ∃j : Fin n,∃x,j.val< i.val ∧ (H.step j).source=some x ∧ H.cut i=x+1 := by
  induction i using Fin.induction with
  | zero => exact .inl (fun j h=>by change j.val<0 at h;omega)
  | succ i ih =>
    obtain h|⟨x,is,_,up⟩:=(H.step i).source_step
    · rcases ih with none|⟨j,x,ji,is,old⟩
      · left
        intro j ji
        by_cases equality:j=i
        · exact equality ▸ h.1
        · exact none j (by change j.val< i.val; have:=Fin.val_ne_of_ne equality; change j.val< i.val+1 at ji; omega)
      · exact .inr ⟨j,x,by change j.val< i.val at ji;change j.val< i.val+1;omega,is,h.2.trans old⟩
    · exact .inr ⟨i,x,by change i.val< i.val+1;omega,is,up⟩

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.SweepRow.from_query
#print axioms SplaySplit.Perturbed.Packet.SweepRow.original_contacts
#print axioms SplaySplit.Perturbed.Packet.SweepRow.original_extra

#print axioms SplaySplit.Perturbed.Packet.SweepRow.cash_row
#print axioms SplaySplit.Perturbed.Packet.SweepRow.positive_row
#print axioms SplaySplit.Perturbed.Packet.SweepRow.extraFee_le

#print axioms SplaySplit.Perturbed.Packet.SweepRow.source_step
#print axioms SplaySplit.Perturbed.Packet.Sweep.floor_origin
