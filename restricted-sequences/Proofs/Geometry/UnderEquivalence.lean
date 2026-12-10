import Geometry.ArmEquivalence

/-! A capped near threshold survives replay on an arbitrary Cartesian-equivalent
profile. An old rejected suffix record lies below the removed source in the
original list, and remains below its counterpart after replay. -/
namespace DequeUnderEquiv
open DequeEquiv DequeHeights
attribute [local instance] Classical.propDecidable

def Selected (f : Word) (cut : Int) (i : Nat) := NearRecord f i ∧ cut<f i

private theorem least (P : Nat→Prop) (n : Nat) :
    (∃i,i<n ∧ P i) → ∃j,j<n ∧ P j ∧ ∀i,i<n→P i→j≤i := by
  induction n with
  | zero => rintro ⟨i,lt,_⟩; omega
  | succ n ih =>
    rintro ⟨i,lt,h⟩
    by_cases prev : ∃i,i<n ∧ P i
    · obtain ⟨j,lj,yes,minimal⟩ := ih prev
      refine ⟨j,by omega,yes,?_⟩
      intro z lz good
      by_cases before:z<n
      · exact minimal _ before good
      · omega
    · have eq : i=n := by
        by_cases earlier : i<n
        · exact False.elim (prev ⟨i,earlier,h⟩)
        · omega
      refine ⟨n,by omega,eq ▸ h,?_⟩
      intro z _ hit
      by_cases old : z<n
      · exact False.elim (prev ⟨z,old,hit⟩)
      · omega

/-- Rejected survivor records are at most the replay source height. Includes
a tie with the old source, on which the full-prefix record must also fail. -/
private theorem reject_below_source {a b k : Int} {xs ys : List Int} {i : Nat}
    (eq : Profiles (a::xs) (b::ys)) (il : i<xs.length) (bound : k≤a)
    (record : NearRecord (atHeight ys) i) (cold : ¬Selected (atHeight xs) k i) :
    atHeight ys i≤b := by
  have tails := profiles_tail eq
  have same : NearRecord (atHeight xs) i ↔ NearRecord (atHeight ys) i := same_near_records tails.2 il
  have old := same.mpr record
  have cap : atHeight xs i≤a := by
    apply Int.le_of_not_gt; intro above
    exact cold ⟨old,by omega⟩
  have heads := same_near_records eq.2 (x:=i+1) (by simp; omega)
  rw [near_cons,near_cons] at heads
  by_cases high : b<atHeight ys i
  · have := (heads.mpr ⟨high,record⟩).1; omega
  · omega

theorem matched_deletion {a b : Int} {xs ys : List Int} (eq : Profiles (a::xs) (b::ys)) (cut : Int) :
    ∃ bound : Int, bound≤b ∧ ∀i,i<xs.length→
      (Selected (atHeight xs) (min cut a) i ↔ Selected (atHeight ys) bound i) := by
  let k := min cut a
  have cap : k≤a := Int.min_le_right .. 
  have tail : Profiles xs ys := profiles_tail eq
  have recs {i : Nat} (ih : i<xs.length) :
      NearRecord (atHeight xs) i ↔ NearRecord (atHeight ys) i := same_near_records tail.2 ih
  by_cases any : ∃i, i<xs.length ∧ Selected (atHeight xs) k i
  · obtain ⟨j,inside,taken,first⟩ := least (Selected (atHeight xs) k) xs.length any
    refine ⟨min (atHeight ys j-1) b,Int.min_le_right ..,?_⟩
    intro i ih
    change Selected _ k _ ↔ _
    constructor
    · intro yes
      have le := first i ih yes
      have yr := (recs ih).mp yes.1
      refine ⟨yr,?_⟩
      have low := Int.min_le_left (atHeight ys j-1) b
      by_cases eq : j=i
      · subst j; omega
      · have := yr j (by omega); omega
    · intro yes
      by_cases old : Selected (atHeight xs) k i
      · exact old
      · have low := reject_below_source eq ih cap yes.1 old
        have gap : atHeight ys i≤atHeight ys j-1 := by
          by_cases lt : i<j
          · have := (recs inside).mp taken.1 i lt; omega
          · by_cases e : i=j
            · exact False.elim (old (e ▸ taken))
            · have orig := (recs ih).mpr yes.1
              have hr := orig j (by omega)
              exact False.elim (old ⟨orig,by have := taken.2; omega⟩)
        have := Int.le_min.mpr ⟨gap,low⟩
        have := yes.2; omega
  · refine ⟨b,Int.le_refl _,?_⟩
    intro i ih
    constructor
    · intro yes; exact False.elim (any ⟨i,ih,yes⟩)
    · intro yes
      have no : ¬Selected (atHeight xs) k i := fun h=>any ⟨i,ih,h⟩
      have := reject_below_source eq ih cap yes.1 no
      have := yes.2; omega

theorem fresh_tail {s : Int} {xs : List Int} (fresh : Fresh s xs) : Fresh s xs.tail := by
  intro i hi
  rw [height_tail]
  apply fresh
  simp [List.length_tail] at hi; omega

theorem fresh_scanFrom_at {s : Int} {xs : List Int} {i : Nat} (fresh : Fresh s xs)
    (cut : Int) (ih : i<xs.length) : atHeight (scanFrom s cut xs) i=s ↔ Selected (atHeight xs) cut i := by
  rw [scanFrom_at _ _ _ _ ih]
  unfold Selected
  split <;> simp_all [Int.ne_of_lt (fresh i ih)]

theorem profiles_deletion {a b s t : Int} {xs ys : List Int} (eq : Profiles (a::xs) (b::ys))
    (sf : Fresh s (a::xs)) (tg : Fresh t (b::ys)) (cut : Int) :
    ∃ bound : Int, bound≤b ∧
      (∀i,i<xs.length→(Selected (atHeight xs) (min cut a) i ↔ Selected (atHeight ys) bound i)) ∧
      Profiles (scanFrom s (min cut a) xs) (scanFrom t bound ys) := by
  obtain ⟨bound,lo,same⟩ := matched_deletion eq cut
  have tail : Profiles xs ys := profiles_tail eq
  have len : xs.length=ys.length := tail.1
  have left : Fresh s xs := fresh_tail sf
  have right : Fresh t ys := fresh_tail tg
  refine ⟨bound,lo,same,by simp [len],?_⟩
  rw [scanFrom_length]
  have sim := stamp_equiv tail.2 same left (fun y h=>right y (by omega))
  have scan_eq (v c : Int) (ws : List Int) (i : Nat) (ih : i<ws.length) :
      atHeight (scanFrom v c ws) i=stamp (atHeight ws) (Selected (atHeight ws) c) v i := by
    rw [scanFrom_at _ _ _ _ ih]
    by_cases h : NearRecord (atHeight ws) i ∧ c<atHeight ws i <;> simp [stamp,Selected,h]
  apply Equivalent.trans (equal_equiv (fun x h=>scan_eq s (min cut a) xs x h))
  apply sim.trans
  exact (equal_equiv (fun x h=>scan_eq t bound ys x (by omega))).symm

end DequeUnderEquiv
