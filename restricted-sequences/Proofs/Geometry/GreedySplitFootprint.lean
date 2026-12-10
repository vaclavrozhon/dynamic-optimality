import Geometry.GreedyStaticPrune

/-! The interval of active keys in chronological split Greedy is exactly the
interval cut out by all earlier pivots. Its first-touch times agree with those
of ordinary, nondestructive Greedy, although later touch rows can differ. -/
namespace DequeGeometry.GreedySplit
open GreedyStatic
noncomputable section
open Classical

def Active (w:Nat→Int) (i:Nat) (x y:Int) := ∀j,i>j → ¬ Between x y (w j)

def visible (D:Keys) (h:GreedyStatic.Profile) (w:Nat→Int) (i:Nat) (y:Int) : Prop :=
  Active w i (w i) y ∧ Mark D h (w i) y

def profile (D:Keys) (h:GreedyStatic.Profile) (base:Int) (w:Nat→Int) : Nat→GreedyStatic.Profile
  | 0=>h
  | i+1=>fun y=>if visible D (profile D h base w i) w i y then base+i+1 else profile D h base w i y

abbrev contact (D:Keys) (h:GreedyStatic.Profile) (base:Int) (w:Nat→Int) (i:Nat) :=
  visible D (profile D h base w i) w i

def seen (D:Keys) (h:GreedyStatic.Profile) (base:Int) (w:Nat→Int) (n:Nat) (y:Int) :=
  ∃ i,i<n ∧ contact D h base w i y

theorem before_first {D h base w t y} (unseen:¬seen D h base w t y) : profile D h base w t y=h y:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have old:¬contact D h base w t y:=fun hit=>unseen ⟨_,Nat.lt_succ_self _,hit⟩
    exact (ite_eq_right old).trans (ih (fun ⟨i,lt,h⟩=>unseen ⟨i,by omega,h⟩))

theorem initial_le (D h base w) (cold:∀z,D z→h z≤base) (t:Nat) (z:Int) : h z≤profile D h base w t z:=by
  induction t with
  | zero=>exact Int.le_refl _
  | succ t ih=>
    unfold profile
    split
    · rename_i m;have:=cold z m.2.1; omega
    · exact ih

private theorem exists_succ {g:Nat→Prop} (n:Nat) :
    (∃i,i<n+1 ∧ g i) ↔ (∃i,i<n ∧ g i) ∨ g n:=by
  constructor
  · rintro ⟨i,lt,m⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with a|rfl
    · exact .inl ⟨i,a,m⟩
    · exact .inr m
  · rintro (⟨i,lt,m⟩|m)
    · exact ⟨i,by omega,m⟩
    · exact ⟨n,by omega,m⟩

theorem first_calendar {D h base w} (cold:∀z,D z→h z≤base) (n:Nat) (y:Int) :
    seen D h base w n y ↔ ∃i,i<n ∧ Mark D h (w i) y:=by
  induction n generalizing y with
  | zero=>simp [seen]
  | succ n ih=>
    change (∃i,i<n+1 ∧ contact D h base w i y) ↔ _
    rw [exists_succ,exists_succ]
    by_cases past:seen D h base w n y
    · exact iff_of_true (.inl past) (.inl ((ih y).mp past))
    have virgin:=before_first past
    have avoid:¬∃i,i<n ∧ Mark D h (w i) y:=fun e=>past ((ih y).mpr e)
    simp only [show ¬∃i,i<n ∧ contact D h base w i y from past,avoid,false_or]
    constructor
    · intro hit
      exact ⟨hit.2.1,fun z zm loc ne=>by
        have lt:=hit.2.2 z zm loc ne;have ge:=initial_le D h base w cold n z;omega⟩
    · intro initial
      refine ⟨fun j jt loc=>avoid ⟨j,jt,mark_inside initial loc⟩,initial.1,?_⟩
      intro z zm loc ne
      have keep:¬ seen D h base w n z:=by
        intro hot
        obtain ⟨i,it,record⟩:=(ih z).mp hot
        exact avoid ⟨i,it,mark_trans record (mark_inside initial loc)⟩
      rw [before_first keep,virgin]
      exact initial.2 _ zm loc ne

theorem first_agrees {D h base w} (cold:∀z,D z→h z≤base) (n:Nat) (y:Int) :
    seen D h base w n y ↔ GreedyStatic.Seen D h base w n y:=
  (first_calendar cold n y).trans (exact_support cold n y).symm

theorem active_inside {w t x y z} (a:Active w t x y) (loc:Between x y z) : Active w t x z:=by
  intro j jt pos
  apply a j jt
  unfold Between at *;omega

theorem local_visible (D h w t y) :
    visible D h w t y ↔ Mark (fun z=>D z ∧ Active w t (w t) z) h (w t) y:=by
  constructor
  · rintro ⟨a,m⟩
    exact ⟨⟨m.1,a⟩,fun z zm loc ne=>m.2 z zm.1 loc ne⟩
  · rintro ⟨⟨ym,a⟩,compare⟩
    exact ⟨a,ym,fun z zm loc ne=>compare z ⟨zm,active_inside a loc⟩ loc ne⟩

/-- Erasing every key outside the initial search-path union preserves every
actual split row, including all repeated contacts, on its original names. -/
theorem contraction {D K:Keys} {h g:GreedyStatic.Profile} {s:Int} {w:Nat→Int} {n:Nat}
    (cold:∀z,D z→h z≤s) (incl:∀z,K z→D z) (initial:∀z,K z→h z=g z)
    (covers:∀i,i<n→∀z,Mark D h (w i) z→K z) (t:Nat) (bounded:t≤n) :
    (∀z,K z→profile D h s w t z=profile K g s w t z) ∧
    (t<n → ∀z,contact D h s w t z ↔ contact K g s w t z):=by
  have row (i:Nat) (live:i<n) (p:∀z,K z→profile D h s w i z=profile K g s w i z) (y:Int) :
      contact D h s w i y ↔ contact K g s w i y:=by
    have all (z:Int) (hit:contact D h s w i z) : K z:=by
      obtain ⟨j,jt,record⟩:=(first_calendar cold (i+1) z).mp ⟨i,by omega,hit⟩
      exact covers j (by omega) z record
    rw [contact,contact,local_visible,local_visible]
    by_cases keep:K y ∧ Active w i (w i) y
    · exact contract_mark (fun z hz=>⟨incl z hz.1,hz.2⟩) (fun z hz=>p z hz.1)
        (fun z hit=>⟨all z ((local_visible ..).mpr hit),hit.1.2⟩) keep
    · exact ⟨fun hit=>(keep ⟨all y ((local_visible ..).mpr hit),hit.1.2⟩).elim,fun mark=>(keep mark.1).elim⟩
  have same (i:Nat) (hi:i≤n) : ∀z,K z→profile D h s w i z=profile K g s w i z:=by
    induction i with
    | zero=>exact initial
    | succ i ih=>
      have pre:=ih (by omega)
      intro z zm
      have eq:=row i (by omega) pre z
      change (if contact D h s w i z then _ else _)=(if contact K g s w i z then _ else _)
      by_cases yes : contact D h s w i z
      · simp only [yes,eq.mp yes,ite_true]
      · have no : ¬contact K g s w i z:=fun h=>yes (eq.mpr h)
        rw [ite_eq_right yes,ite_eq_right no,pre z zm]
  exact ⟨same t bounded,fun ht=>row t ht (same t bounded)⟩

end
end DequeGeometry.GreedySplit
#print axioms DequeGeometry.GreedySplit.first_agrees
#print axioms DequeGeometry.GreedySplit.contraction
