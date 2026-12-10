import Geometry.InitialTree

/-! A key touched by some positive search row is exactly one of the
records of an original time-zero row from one of that prefix's requests.
The statement permits repeated searches and weak ties. -/
namespace DequeGeometry.GreedyStatic
noncomputable section
open Classical

abbrev Profile := Int→Int

def Mark (D : Keys) (h : Profile) (x y : Int) :=
  D y ∧ ∀z,D z→Between x y z→z≠y→h z<h y

def heights (D : Keys) (h : Profile) (start : Int) (word : Nat→Int) : Nat→Profile
  | 0 => h
  | n+1 => fun z=>if Mark D (heights D h start word n) (word n) z then start+n+1 else heights D h start word n z

def Seen (D : Keys) (h : Profile) (start : Int) (word : Nat→Int) (n : Nat) (z : Int) :=
  ∃t,t<n ∧ Mark D (heights D h start word t) (word t) z

private theorem coord_union {a b c z : Int} (inside : Between a c z) :
    Between a b z ∨ Between b c z := by unfold Between at *;omega

theorem mark_trans {D : Keys} {h : Profile} {x y z : Int} (a : Mark D h x y)
    (b : Mark D h y z) : Mark D h x z := by
  by_cases yz : y=z
  · exact yz ▸ a
  have lt:=b.2 y a.1 (between_left ..) yz
  refine ⟨b.1,fun w wm between wz=>?_⟩
  rcases coord_union (b:=y) between with first|second
  · by_cases same : w=y
    · exact same ▸ lt
    · exact Int.lt_trans (a.2 _ wm first same) lt
  · exact b.2 _ wm second wz

theorem mark_inside {D : Keys} {h : Profile} {x y z : Int} (rec : Mark D h x z)
    (loc : Between x z y) : Mark D h y z := by
  refine ⟨rec.1,fun w m span ne=>rec.2 w m ?_ ne⟩
  unfold Between at *;omega

theorem source_mark {D : Keys} {h : Profile} {x : Int} (mem : D x) : Mark D h x x := by
  refine ⟨mem,fun _ _ loc ne=>?_⟩
  unfold Between at loc;omega

theorem heights_old {D : Keys} {h : Profile} {s : Int} {w : Nat→Int} {y : Int}
    {t : Nat} (untouched : ¬Seen D h s w t y) : heights D h s w t y=h y := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have here : ¬Mark D (heights D h s w t) (w t) y:=fun m=>untouched ⟨t,Nat.lt_succ_self _,m⟩
    simp only [heights,ite_eq_right here]
    exact ih (fun ⟨i,lt,m⟩=>untouched ⟨i,(by omega),m⟩)

theorem heights_ge {D : Keys} {h : Profile} {s : Int} {w : Nat→Int}
    (fresh : ∀z,D z→h z≤s) (t : Nat) (z : Int) : h z≤heights D h s w t z := by
  induction t with
  | zero=>exact Int.le_refl _
  | succ t ih=>
    unfold heights
    split
    · rename_i hit
      have := fresh z hit.1; omega
    · exact ih

theorem exact_support {D : Keys} {h : Profile} {s : Int} {w : Nat→Int}
    (fresh : ∀z,D z→h z≤s) (t : Nat) (y : Int) :
    Seen D h s w t y ↔ ∃i,i<t ∧ Mark D h (w i) y := by
  induction t generalizing y with
  | zero=>simp [Seen]
  | succ t ih=>
    have reduce {g : Nat→Int→Prop} {x} : (∃i,i<t+1 ∧ g i x) ↔ (∃i,i<t ∧ g i x) ∨ g t x := by
      constructor
      · rintro ⟨i,lt,m⟩;by_cases same : i=t
        · exact .inr (same ▸ m)
        · exact .inl ⟨i,by omega,m⟩
      · rintro (⟨i,lt,m⟩|m)
        · exact ⟨i,by omega,m⟩
        · exact ⟨t,by omega,m⟩
    change (∃i,i<t+1 ∧ Mark D (heights D h s w i) (w i) y) ↔ _
    rw [reduce,reduce]
    by_cases past : Seen D h s w t y
    · exact iff_of_true (.inl past) (.inl ((ih y).mp past))
    have noStatic : ¬∃i,i<t ∧ Mark D h (w i) y := fun e=>(past ((ih y).mpr e))
    simp only [show ¬∃i,i<t ∧ Mark D (heights D h s w i) (w i) y from past,noStatic,
      false_or]
    have old := heights_old past
    constructor
    · intro trueHit
      exact ⟨trueHit.1,fun z zm loc ne=>by
        have lt:=trueHit.2 z zm loc ne;have lower:=heights_ge (w:=w) fresh t z;omega⟩
    · intro orig
      refine ⟨orig.1,fun z zm loc ne=>?_⟩
      have cold : ¬Seen D h s w t z:=by
        intro hot
        obtain ⟨i,lt,oldHit⟩:=(ih z).mp hot
        exact noStatic ⟨i,lt,mark_trans oldHit (mark_inside orig loc)⟩
      rw [heights_old cold,old]
      exact orig.2 _ zm loc ne

end
end DequeGeometry.GreedyStatic
