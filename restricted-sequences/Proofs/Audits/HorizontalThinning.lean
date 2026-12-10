import Audits.HorizontalPattern

/-! Keep every (d)-th one in each row. Two kept columns leave at least
(d+1) original columns in their inclusive interval on that same row. -/
namespace DequeHorizontal.Thinning
open DequeMatrix

def kept (d : Nat) (m : Matrix) : Matrix :=
  fun i j => m i j && decide ((rowSum m i j+1)%d=0)

theorem base {d : Nat} {m : Matrix} {i j : Nat} (h : kept d m i j=true) :
    m i j=true := by
  simp [kept] at h; exact h.1

private theorem divisible {d : Nat} {m : Matrix} {i j : Nat} (h : kept d m i j=true) :
    (rowSum m i j+1)%d=0 := by
  simp [kept] at h; exact h.2

private theorem step (m : Matrix) (i j : Nat) :
    rowSum m i (j+1)=rowSum m i j+(if m i j then 1 else 0) := rfl

theorem row_kept (m : Matrix) (d i c : Nat) :
    rowSum (kept d m) i c=rowSum m i c/d := by
  induction c with
  | zero => simp [rowSum,sum]
  | succ c ih =>
    rw [step,step,ih]
    by_cases h : m i c=true
    · by_cases eq : (rowSum m i c+1)%d=0
      · simp [kept,h,eq,Nat.succ_div_of_mod_eq_zero eq]
      · simp [kept,h,eq,Nat.succ_div_of_mod_ne_zero eq]
    · simp [kept,h]

theorem matrix_mass (m : Matrix) {d : Nat} (hd : 0<d) (r c : Nat) :
    mass m r c≤d*mass (kept d m) r c+d*r := by
  induction r with
  | zero => simp [mass,sum]
  | succ r ih =>
    have a := Nat.div_add_mod (rowSum m r c) d
    have b := Nat.mod_lt (rowSum m r c) hd
    have bound : rowSum m r c ≤ d*rowSum (kept d m) r c+d := by rw [row_kept]; omega
    change mass m r c+rowSum m r c≤d*(mass (kept d m) r c+rowSum (kept d m) r c)+d*(r+1)
    rw [Nat.mul_add,Nat.mul_succ]
    omega

private theorem monotone (m : Matrix) (i : Nat) {a b : Nat} (h : a≤b) :
    rowSum m i a≤rowSum m i b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [step]; omega

private theorem strict {m : Matrix} {i a b : Nat} (h : a<b) (hit : m i a=true) :
    rowSum m i a<rowSum m i b := by
  have k := monotone m i (a:=a+1) (b:=b) (by omega)
  rw [step,hit] at k
  simp only [ite_true] at k
  omega

private theorem realize {m : Matrix} {i c t : Nat} (h : t<rowSum m i c) :
    ∃j<c, m i j=true ∧ rowSum m i j=t := by
  induction c with
  | zero => simp [rowSum,sum] at h
  | succ c ih =>
    by_cases prev : t<rowSum m i c
    · obtain ⟨j,hj,hit,eq⟩ := ih prev
      exact ⟨j,by omega,hit,eq⟩
    · cases hit : m i c with
      | false => rw [step,hit] at h; simp_all
      | true =>
        rw [step,hit] at h
        exact ⟨c,by omega,hit,by simp at h; omega⟩

private theorem multiple_gap {a b d : Nat} (lt : a<b) (one : a%d=0) (two : b%d=0) :
    a+d≤b := by
  have m := Nat.div_add_mod a d
  have n := Nat.div_add_mod b d
  rw [one,Nat.add_zero] at m
  rw [two,Nat.add_zero] at n
  have order : a/d<b/d := by
    by_cases h : a/d<b/d
    · exact h
    · have hh := Nat.mul_le_mul_left d (show b/d≤a/d by omega)
      omega
  have key := Nat.mul_le_mul_left d order
  change d*(a/d+1)≤d*(b/d) at key
  rw [Nat.mul_succ,m,n] at key
  exact key

/-- All chosen columns in the inclusive interval are ones on the original
row; their number includes both endpoint positions. -/
theorem between {m : Matrix} {d i a b : Nat} (lt : a<b)
    (lo : kept d m i a=true) (hi : kept d m i b=true) :
    ∃js : List Nat, js.Pairwise (·<·) ∧ js.length=d+1 ∧
      ∀j∈js, a≤j ∧ j≤b ∧ m i j=true := by
  classical
  have k := strict lt (base lo)
  have mg := multiple_gap (Nat.add_lt_add_right k 1) (divisible lo) (divisible hi)
  have notempty (q : Fin (d+1)) : ∃j<b+1, m i j=true ∧ rowSum m i j=rowSum m i a+q.val := by
    apply realize
    rw [step,base hi]
    have := q.isLt
    simp
    omega
  let col (q : Fin (d+1)) := Classical.choose (notempty q)
  have prop (q : Fin (d+1)) := Classical.choose_spec (notempty q)
  have inside (q : Fin (d+1)) : a≤col q ∧ col q≤b ∧ m i (col q)=true := by
    have h := prop q
    change col q<b+1 ∧ m i (col q)=true ∧ rowSum m i (col q)=rowSum m i a+q.val at h
    have lower : a≤col q := by
      by_cases ahead : a≤col q
      · exact ahead
      · have ff := strict (show col q<a by omega) h.2.1
        omega
    exact ⟨lower,by omega,h.2.1⟩
  have inc {q v : Fin (d+1)} (h : q<v) : col q<col v := by
    by_cases before : col q<col v
    · exact before
    · have flip := monotone m i (show col v≤col q by omega)
      have p := (prop q).2.2
      have s := (prop v).2.2
      change rowSum m i (col q)=_ at p
      change rowSum m i (col v)=_ at s
      change q.val<v.val at h
      omega
  refine ⟨List.ofFn col, ?_, by simp, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro l u hl hu h
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact inc h
  · intro j hj
    obtain ⟨q,eq⟩ := List.mem_ofFn.mp hj
    exact eq ▸ inside q

/-- A horizontal pair in the thinned matrix lifts to enough original
central hits. Singleton witnesses keep their exact physical row/column. -/
theorem avoids {k b d r c : Nat} {m : Matrix} (hb : b≤d+1)
    (good : AvoidMany k b m r c) : AvoidDouble k (kept d m) r c := by
  rw [double_iff]
  intro G x y left mid right hx hy
  let fill (p : DequeOscMatrix.Mark (kept d m) r c) : DequeOscMatrix.Mark m r c :=
    ⟨p.row,p.col,p.rowBound,p.colBound,base p.hit⟩
  let F := G.map fill G.later G.laterBound (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => h) (fun _ h => h)
  obtain ⟨js,ord,n,hits⟩ := between mid hx hy
  have count := good F js ord (by
    intro j hj
    obtain ⟨lo,hi,hit⟩ := hits j hj
    exact ⟨Nat.lt_of_lt_of_le left lo,Nat.lt_of_le_of_lt hi right,hit⟩)
  omega

/-- Finite rectangular transfer for all positive tuple widths. -/
theorem many_budget {k b r c C : Nat} {m : Matrix} (hb : 0<b)
    (good : AvoidMany k b m r c)
    (doubleBound : ∀a : Matrix, AvoidDouble k a r c → mass a r c≤C) :
    mass m r c≤b*(C+r) := by
  have ok := avoids (d:=b) (by omega) good
  have h := Nat.mul_le_mul_left b (doubleBound (kept b m) ok)
  have fee := matrix_mass m hb r c
  rw [Nat.mul_add]
  omega

end DequeHorizontal.Thinning
