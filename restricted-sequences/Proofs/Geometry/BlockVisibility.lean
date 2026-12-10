import Geometry.UnderEquivalence

/-! A passive block can pay for all strict record hits with its two end
skylines and two units per productive row. A departing source pays its own
scan from the old near skyline. All inequalities include tied heights. -/
namespace DequeBlocks
open DequeEquiv DequeUnderEquiv DequeHeights
attribute [local instance] Classical.propDecidable

private noncomputable def chosen (n : Nat) (P : Nat→Prop) := (List.range n).filter (fun i=>decide (P i))

private theorem member {n i : Nat} {P : Nat→Prop} : i∈chosen n P ↔ i<n ∧ P i := by simp [chosen]

private theorem distinct (n : Nat) (P : Nat→Prop) : (chosen n P).Nodup := List.filter_sublist.nodup List.nodup_range

private theorem monotone {n : Nat} {A B : Nat→Prop} (inc : ∀i,i<n→A i→B i) :
    (chosen n A).length≤(chosen n B).length := by
  apply (distinct n A).length_le_of_subset
  intro i hi
  obtain ⟨bound,yes⟩ := member.mp hi
  exact member.mpr ⟨bound,inc i bound yes⟩

private theorem split_length (n : Nat) (A B : Nat→Prop) :
    (chosen n A).length=(chosen n (fun i=>A i ∧ B i)).length+
      (chosen n (fun i=>A i ∧ ¬B i)).length := by
  induction n with
  | zero => simp [chosen]
  | succ n ih =>
    by_cases a:A n <;> by_cases b:B n <;>
      simp [chosen,List.range_succ,a,b] at ih ⊢ <;> omega

private theorem single {n : Nat} {P : Nat→Prop}
    (one : ∀i j,i<n→j<n→P i→P j→i=j) : (chosen n P).length≤1 := by
  by_cases yes : ∃i, i∈chosen n P
  · obtain ⟨i,m⟩ := yes
    have sub : chosen n P⊆[i] := by
      intro j mj
      obtain ⟨il,ip⟩ := member.mp m
      obtain ⟨jl,jp⟩ := member.mp mj
      simp [one j i jl il jp ip]
    simpa using (distinct n P).length_le_of_subset sub
  · have empty : chosen n P=[] := List.eq_nil_iff_forall_not_mem.mpr (fun i m=>yes ⟨i,m⟩)
    simp [empty]

noncomputable def leftSize (xs : List Int) : Nat :=
  (chosen xs.length (NearRecord (atHeight xs))).length

noncomputable def potential (xs : List Int) : Nat := leftSize xs+leftSize xs.reverse

@[simp] theorem potential_reverse (xs : List Int) : potential xs.reverse=potential xs := by
  simp [potential,Nat.add_comm]

theorem potential_le (xs : List Int) : potential xs≤2*xs.length := by
  have le (ys : List Int) : leftSize ys≤ys.length := by
    have h := List.length_filter_le (p:=fun i=>decide (NearRecord (atHeight ys) i)) (l:=List.range ys.length)
    simpa [leftSize,chosen] using h
  have a := le xs
  have b := le xs.reverse
  simp only [List.length_reverse] at b
  unfold potential; omega

private theorem count_by_indices (xs : List Int) (s : Int) :
    xs.count s=(chosen xs.length (fun i=>atHeight xs i=s)).length := by
  let vs := (List.range xs.length).map (atHeight xs)
  have size : vs=xs := by
    apply List.ext_getElem
    · simp [vs]
    · intro i hi hj
      simp [vs,atHeight,List.getElem?_eq_getElem hj]
  calc
    xs.count s = vs.count s := congrArg (List.count s) size.symm
    _ = (chosen xs.length (fun i=>atHeight xs i=s)).length := by
      have tally (rs : List Nat) : (rs.map (atHeight xs)).count s =
          (rs.filter (fun i=>decide (atHeight xs i=s))).length := by
        induction rs with
        | nil => rfl
        | cons i rest ih => by_cases e : atHeight xs i=s <;> simp [e,ih]
      unfold vs chosen
      rw [tally]
      congr 2
      funext i
      by_cases h : atHeight xs i=s <;> simp [h]

private theorem fresh_of_members {s : Int} {xs : List Int} (f : ∀v∈xs,v<s) : Fresh s xs := by
  intro i hi
  simpa [atHeight,List.getElem?_eq_getElem hi] using f _ (List.getElem_mem hi)

private theorem scan_number (s : Int) (xs : List Int) (f : Fresh s xs) :
    (scan s xs).count s=leftSize xs := by
  rw [count_by_indices]
  unfold leftSize
  rw [scan_length]
  apply Nat.le_antisymm
  · apply monotone; intro i hi; exact (fresh_scan_at f hi).mp
  · apply monotone; intro i hi; exact (fresh_scan_at f hi).mpr

theorem source_pay (s x : Int) (xs : List Int) (fresh : ∀v∈x::xs,v<s) :
    1+(scanFrom s x xs).count s≤potential (x::xs) := by
  have fee := scan_number s (x::xs) (fresh_of_members fresh)
  simp [scan] at fee
  unfold potential; omega

/-- In an equal-length array made by raising some positions to one common top,
at most one top is a new near record. Every cold near record already existed. -/
private theorem lifted {old new : List Int} {s : Int} (size : new.length=old.length)
    (raised : ∀i,i<old.length→atHeight old i≤atHeight new i)
    (cold : ∀i,i<old.length→atHeight new i≠s→atHeight new i=atHeight old i) :
    leftSize new ≤ 1+(chosen old.length (fun i=>NearRecord (atHeight old) i ∧ atHeight new i≠s)).length := by
  let hot := fun i=>atHeight new i=s
  have pieces := split_length old.length (NearRecord (atHeight new)) hot
  have one : (chosen old.length (fun i=>NearRecord (atHeight new) i ∧ hot i)).length≤1 := by
    apply single
    intro i j _ _ p q
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have := q.1 i lt; have hp := p.2; have hq := q.2; dsimp [hot] at hp hq; omega
    · exact eq
    · have := p.1 j gt; have hp := p.2; have hq := q.2; dsimp [hot] at hp hq; omega
  have few := monotone (n:=old.length) (A:=fun i=>NearRecord (atHeight new) i ∧ ¬hot i)
    (B:=fun i=>NearRecord (atHeight old) i ∧ atHeight new i≠s) (by
      intro i hi p
      refine ⟨?_,p.2⟩
      intro j ji
      have l := raised j (by omega)
      have u := p.1 j ji
      rw [cold i hi p.2] at u
      omega)
  unfold leftSize
  rw [size]
  omega

private theorem mark_controls (s b : Int) (xs : List Int) (fresh : Fresh s xs) :
    (∀i,i<xs.length→atHeight xs i≤atHeight (scanFrom s b xs) i) ∧
    (∀i,i<xs.length→atHeight (scanFrom s b xs) i≠s→atHeight (scanFrom s b xs) i=atHeight xs i) := by
  constructor
  · intro i ih
    rw [scanFrom_at _ _ _ _ ih]
    split <;> have := fresh i ih <;> omega
  · intro i ih
    rw [scanFrom_at _ _ _ _ ih]
    split <;> simp

theorem scan_pay (s b : Int) (xs : List Int) (fresh : ∀x∈xs,x<s) :
    (scanFrom s b xs).count s + potential (scanFrom s b xs) ≤
      potential xs+2*(if (scanFrom s b xs).count s=0 then 0 else 1) := by
  let ys := scanFrom s b xs
  have len : ys.length=xs.length := scanFrom_length ..
  have ff := fresh_of_members fresh
  obtain ⟨raised,cold⟩ := mark_controls s b xs ff
  by_cases zero : ys.count s=0
  · have no := List.count_eq_zero.mp zero
    have equal : ys=xs := by
      apply List.ext_getElem len
      intro i hi hi'
      have old := cold i hi' (by
        intro e
        have m : atHeight ys i∈ys := by simp [atHeight,List.getElem?_eq_getElem hi,List.getElem_mem]
        exact no (e ▸ m))
      simpa [ys,atHeight,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi'] using old
    change ys.count s+potential ys≤_+2*(if ys.count s=0 then 0 else 1)
    rw [zero]; simp [equal]
  · have left := lifted (s:=s) (old:=xs) (new:=ys) len raised cold
    have right := lifted (s:=s) (old:=xs.reverse) (new:=ys.reverse) (by simp [len]) (by
      intro i hi
      simp only [List.length_reverse] at hi
      rw [height_reverse _ _ hi,height_reverse _ _ (len ▸ hi),len]
      exact raised _ (by omega)) (by
      intro i hi
      simp only [List.length_reverse] at hi
      rw [height_reverse _ _ hi,height_reverse _ _ (len ▸ hi),len]
      exact cold _ (by omega))
    have full : (chosen xs.reverse.length (fun i=>NearRecord (atHeight xs.reverse) i ∧ atHeight ys.reverse i≠s)).length≤leftSize xs.reverse :=
      monotone (fun _ _ h=>h.1)
    let hot := fun i=>atHeight ys i=s
    have newMarks : ys.count s=(chosen xs.length hot).length := by rw [count_by_indices,len]
    have bits : (chosen xs.length hot).length≤(chosen xs.length (fun i=>NearRecord (atHeight xs) i ∧ hot i)).length := by
      apply monotone
      intro i hi h
      exact ⟨((fresh_scanFrom_at ff b hi).mp h).1,h⟩
    have sum := split_length xs.length (NearRecord (atHeight xs)) hot
    change ys.count s+(leftSize ys+leftSize ys.reverse)≤leftSize xs+leftSize xs.reverse+2*(if ys.count s=0 then 0 else 1)
    rw [ite_eq_right zero]
    change leftSize xs = _ at sum
    dsimp [hot] at sum bits newMarks
    have compare : (chosen xs.length (fun i=>NearRecord (atHeight xs) i ∧ atHeight ys i≠s)).length≤
        (chosen xs.length (fun i=>NearRecord (atHeight xs) i ∧ ¬atHeight ys i=s)).length :=
      monotone (fun _ _ h=>h)
    omega

end DequeBlocks

namespace DequeBlocks
open DequeEquiv DequeUnderEquiv DequeHeights
attribute [local instance] Classical.propDecidable

@[simp] theorem left_nil : leftSize []=0 := rfl

theorem left_scan_pay (s b : Int) (xs : List Int) (fresh : ∀x∈xs,x<s) :
    (scanFrom s b xs).count s + leftSize (scanFrom s b xs)≤leftSize xs+1 := by
  let ys := scanFrom s b xs
  have len : ys.length=xs.length := scanFrom_length ..
  have ff := fresh_of_members fresh
  obtain ⟨raised,cold⟩ := mark_controls s b xs ff
  have left := lifted (s:=s) (old:=xs) (new:=ys) len raised cold
  let hot := fun i=>atHeight ys i=s
  have newMarks : ys.count s=(chosen xs.length hot).length := by rw [count_by_indices,len]
  have bits : (chosen xs.length hot).length≤(chosen xs.length (fun i=>NearRecord (atHeight xs) i ∧ hot i)).length := by
    apply monotone
    intro i hi h
    exact ⟨((fresh_scanFrom_at ff b hi).mp h).1,h⟩
  have sum := split_length xs.length (NearRecord (atHeight xs)) hot
  change leftSize xs = _ at sum
  dsimp [hot] at sum bits newMarks
  have compare : (chosen xs.length (fun i=>NearRecord (atHeight xs) i ∧ atHeight ys i≠s)).length≤
      (chosen xs.length (fun i=>NearRecord (atHeight xs) i ∧ ¬atHeight ys i=s)).length :=
    monotone (fun _ _ h=>h)
  change ys.count s+leftSize ys≤_
  omega

theorem left_cons (x : Int) (xs : List Int) : leftSize (x::xs)≤1+leftSize xs := by
  have above (ys : List Int) : ∃s : Int,∀v∈ys,v<s := by
    induction ys with
    | nil => exact ⟨0,by simp⟩
    | cons h t ih =>
      obtain ⟨s,le⟩ := ih
      refine ⟨max (h+1) s,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with e | m
      · omega
      · have := le v m; omega
  obtain ⟨s,f⟩ := above (x::xs)
  have ff : Fresh s xs := fresh_of_members (fun v m=>f v (List.mem_cons_of_mem _ m))
  have fee := scan_number s (x::xs) (fresh_of_members f)
  simp [scan] at fee
  have bound : (scanFrom s x xs).count s≤leftSize xs := by
    rw [count_by_indices,scanFrom_length]
    apply monotone
    intro i ih h
    exact ((fresh_scanFrom_at ff x ih).mp h).1
  omega

end DequeBlocks
