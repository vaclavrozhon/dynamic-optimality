import SplayLaminar.PacketMaxLog

/-! Numerical walls of the unqueried component containing a future center.
The clock and the two bounds use the actual original request history. -/
namespace SplayLaminar.Mixed.Center
open SplayTraversal.Physical Finset
noncomputable section

variable {n : Nat} (w : Fin n → Nat)

/-- Nearest lower old request plus one, with zero at a missing lower wall. -/
def lo (c : Nat) (t : Fin (n+1)) :=
  (univ.filter (fun j : Fin n => j.val<t.val ∧ w j<c)).sup (fun j => w j+1)

def hi (M c : Nat) (t : Fin (n+1)) := M-lo (fun j => M-w j) (M-c) t

theorem lo_le_iff {c z : Nat} {t : Fin (n+1)} :
    lo w c t≤z ↔ ∀ j : Fin n, j.val<t.val → w j<c → w j<z := by
  simp [lo, Finset.sup_le_iff]

theorem lo_center (c : Nat) (t : Fin (n+1)) : lo w c t≤c :=
  (lo_le_iff w).2 (fun _ _ h => h)

theorem hi_ge_iff {M c z : Nat} (cap : ∀i,w i≤M) (cm : c≤M) (zm : z≤M)
    {t : Fin (n+1)} : z≤hi w M c t ↔ ∀ j : Fin n, j.val<t.val → c<w j → z<w j := by
  have ll:=lo_center (fun j => M-w j) (M-c) t
  change z ≤ M-lo (fun j => M-w j) (M-c) t ↔ _
  rw [show (z≤M-lo (fun j => M-w j) (M-c) t) ↔ lo (fun j => M-w j) (M-c) t ≤ M-z by omega]
  rw [lo_le_iff]
  constructor
  · intro h j jt cj; have a:=cap j; have b:=h j jt (by omega); omega
  · intro h j jt jc; have a:=cap j; have b:=h j jt (by omega); omega

theorem hi_center {M c : Nat} (cap : ∀i,w i≤M) (cm:c≤M) (t:Fin (n+1)) :
    c≤hi w M c t := (hi_ge_iff w cap cm cm).2 (fun _ _ h=>h)

theorem lo_next (c : Nat) (i : Fin n) :
    lo w c i.succ = if w i<c then max (lo w c i.castSucc) (w i+1) else lo w c i.castSucc := by
  apply Nat.le_antisymm
  · apply (lo_le_iff w).2
    intro j ji jc
    change j.val < i.val+1 at ji
    by_cases eq:j=i
    · subst j; simp [jc]
    · have ji' : j.val < i.castSucc.val := by
        have := fun h : j.val=i.val =>eq (Fin.ext h)
        change j.val < i.val
        omega
      have h: w j<lo w c i.castSucc := (lo_le_iff w).1 (Nat.le_refl _) j ji' jc
      split <;> omega
  · have old : lo w c i.castSucc≤lo w c i.succ := by
      apply (lo_le_iff w).2
      intro j ji jc
      exact (lo_le_iff w).1 (Nat.le_refl _) j (Nat.lt_succ_of_lt ji) jc
    split
    · rename_i under
      have hn: w i<lo w c i.succ :=
        (lo_le_iff w).1 (Nat.le_refl _) i (Nat.lt_succ_self _) under
      omega
    · exact old

theorem hi_next {M c : Nat} (cap : ∀i,w i≤M) (cm:c≤M) (i : Fin n) :
    hi w M c i.succ = if c<w i then min (hi w M c i.castSucc) (w i-1) else hi w M c i.castSucc := by
  change M-lo _ _ i.succ = if _ then min (M-lo _ _ i.castSucc) _ else M-lo _ _ i.castSucc
  rw [lo_next]
  have u:=cap i
  have ll:=lo_center (fun j => M-w j) (M-c) i.castSucc
  by_cases h:c<w i
  · have h':M-w i<M-c:=by omega
    simp only [h,h',ite_true,min_def,max_def]; split_ifs <;> omega
  · have h':¬M-w i<M-c:=by omega
    simp [h,h']

/-- Membership of an unqueried center in the current source component
is symmetric: the current source is between the center's old walls. -/
theorem inside_iff {M c : Nat} (cap : ∀i,w i≤M) (cm:c≤M) {i : Fin n}
    (distinct:Function.Injective w) (pending:∀j < i,w j≠c) :
    lo w c i.castSucc≤w i ∧ w i≤hi w M c i.castSucc ↔ InComponent w i c := by
  rw [lo_le_iff,hi_ge_iff w cap cm (cap i)]
  constructor
  · rintro ⟨lower,upper⟩
    constructor
    · intro j ji jx
      have ne:=pending j ji
      by_contra! h
      have u:=upper j ji (by omega)
      omega
    · intro j ji xj
      have ne:=pending j ji
      by_contra! h
      have l:=lower j ji (by omega)
      omega
  · rintro ⟨lower,upper⟩
    constructor
    · intro j ji jc
      have ne: w j≠w i:=fun h=>Fin.ne_of_lt ji (distinct h)
      by_contra! bad
      have u:=upper j ji (by omega)
      omega
    · intro j ji cj
      have ne:w j≠w i:=fun h=>Fin.ne_of_lt ji (distinct h)
      by_contra! bad
      have l:=lower j ji (by omega)
      omega

/-- Every rank in a future center's current gap is still unqueried. -/
theorem unqueried {M c y : Nat} (cap:∀i,w i≤M) (cm:c≤M) (ym:y≤M) {i:Fin n}
    (pending:∀j < i,w j≠c) (lower:lo w c i.castSucc≤y) (upper:y≤hi w M c i.castSucc) :
    ∀j < i,w j≠y := by
  intro j ji eq
  have ne:=pending j ji
  by_cases h:w j<c
  · have hh:=(lo_le_iff w).1 lower j ji h; omega
  · have hh:=(hi_ge_iff w cap cm ym).1 upper j ji (by omega); omega

theorem same_gap {M c y : Nat} (cap:∀i,w i≤M) (cm:c≤M) (ym:y≤M) {i:Fin n}
    (distinct:Function.Injective w) (pending:∀j < i,w j≠c) (yb:InComponent w i y) :
    (lo w c i.castSucc≤w i ∧ w i≤hi w M c i.castSucc) ↔
    (lo w c i.castSucc≤y ∧ y≤hi w M c i.castSucc) := by
  simp only [lo_le_iff,hi_ge_iff w cap cm (cap i),hi_ge_iff w cap cm ym]
  obtain ⟨lower,upper⟩:=yb
  constructor
  · rintro ⟨l,h⟩
    exact ⟨fun j ji jc=>lower j ji (l j ji jc),fun j ji cj=>upper j ji (h j ji cj)⟩
  · rintro ⟨l,h⟩
    constructor
    · intro j ji jc
      have ne:w j≠w i:=fun eq=>Fin.ne_of_lt ji (distinct eq)
      have a:=l j ji jc
      by_contra! bad
      have b:=upper j ji (by omega)
      omega
    · intro j ji cj
      have ne:w j≠w i:=fun eq=>Fin.ne_of_lt ji (distinct eq)
      have a:=h j ji cj
      by_contra! bad
      have b:=lower j ji (by omega)
      omega
end
end SplayLaminar.Mixed.Center
