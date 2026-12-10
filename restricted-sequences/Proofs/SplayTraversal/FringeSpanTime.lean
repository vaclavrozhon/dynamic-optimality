import SplayTraversal.FringeVisits

namespace SplayTraversal.Fringe
open BinaryTree SplayTree SplayTraversal.Physical

def during {m : Nat} (a b : Fin (m+1)) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>a.val ≤ i.val ∧ i.val < b.val)

@[simp] theorem during_mem {m : Nat} {a b : Fin (m+1)} {i : Fin m} :
    i∈during a b ↔ a.val ≤ i.val ∧ i.val < b.val := by simp [during]

@[simp] theorem during_self {m : Nat} (s : Fin (m+1)) : during s s=∅ := by
  ext i; simp

theorem during_add {m : Nat} {a : Fin (m+1)} {i : Fin m} (le : a ≤ i.castSucc) :
    during a i.succ=insert i (during a i.castSucc) := by
  ext j
  simp only [during_mem,Finset.mem_insert]
  change (a.val ≤ j.val ∧ j.val < i.val+1) ↔ j=i ∨ (a.val ≤ j.val ∧ j.val < i.val)
  constructor
  · intro ⟨aj,ji⟩; by_cases eq:j.val=i.val
    · exact .inl (Fin.ext eq)
    · exact .inr ⟨aj,by omega⟩
  · rintro (rfl|⟨a,j⟩)
    · exact ⟨le,by omega⟩
    · exact ⟨a,by omega⟩

theorem time_telescope {m : Nat} (work charge : Fin m→Nat) (hold : Fin (m+1)→Nat)
    (a b : Fin (m+1)) (le : a ≤ b) (step : ∀i∈during a b,work i+hold i.succ≤hold i.castSucc+charge i) :
    (∑ i ∈ during a b,work i) + hold b ≤ hold a + (∑ i ∈ during a b,charge i) := by
  induction b using Fin.induction with
  | zero=>
    have e:a=0 := Fin.ext (by simpa using le)
    simp [e]
  | succ i ih=>
    by_cases same:a=i.succ
    · simp [same]
    · have back : a < i.succ := lt_of_le_of_ne le same
      have prior:a ≤ i.castSucc := Nat.lt_succ_iff.mp (show a.val < i.val+1 from back)
      have no:i∉during a i.castSucc := by simp
      have inc:=step i (by rw [during_add prior]; simp)
      have prev:=ih prior (fun j h=>step j (by rw [during_add prior]; simp [h]))
      rw [during_add prior,Finset.sum_insert no,Finset.sum_insert no]
      omega

end SplayTraversal.Fringe
