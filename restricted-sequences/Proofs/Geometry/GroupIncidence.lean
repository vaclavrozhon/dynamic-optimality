import Geometry.SplitIncidence

namespace DequeSplit

/-- A half-open range meets at most one of the prescribed fixed spatial parts. -/
def Uniform (gs : List Span) (b n : Nat) : Prop :=
  (gs.filter (fun g => decide (g.lo<b+n ∧ b<g.hi))).length≤1

/-- Consecutive positive homogeneous widths, starting at the absolute rank b. -/
def Admissible (gs : List Span) : Nat → List Nat → Prop
  | _,[] => True
  | b,w::ws => 0<w ∧ Uniform gs b w ∧ Admissible gs (b+w) ws

def contacts (gs : List Span) (row : List Nat) := (gs.map (fun g=>rowHit g row)).sum

def Tree.groupCost (T : Tree) (xs : List Int) (base : Nat) (gs : List Span) :=
  ((T.rows xs base).map (contacts gs)).sum

@[simp] theorem rowHit_nil (g : Span) : rowHit g []=0 := by simp [rowHit,rowFee]

@[simp] theorem contacts_nil (gs : List Span) : contacts gs []=0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simpa [contacts] using ih

theorem contacts_append (gs : List Span) (a b : List Nat) : contacts gs (a++b)≤contacts gs a+contacts gs b := by
  induction gs with
  | nil => simp [contacts]
  | cons g gs ih =>
    have h := rowHit_append g a b
    simp only [contacts,List.map_cons,List.sum_cons] at ih ⊢; omega

theorem contacts_uniform (gs : List Span) (b n : Nat) (q : List Nat)
    (u : Uniform gs b n) (loc : ∀k∈q,b≤k ∧ k<b+n) :
    contacts gs q≤(if q=[] then 0 else 1) := by
  by_cases empty : q=[]
  · simp [empty]
  · simp only [ite_eq_right empty]
    apply Nat.le_trans _ u
    clear u
    induction gs with
    | nil => simp [contacts]
    | cons g gs ih =>
      by_cases yes : g.lo<b+n ∧ b<g.hi
      · have one := rowHit_le_one g q
        simp [contacts,yes] at ih ⊢; omega
      · have zero : rowHit g q=0 := by
          have no : rowHit g q≠1 := by
            intro hit; obtain ⟨k,m,hmem⟩ := rowHit_iff.mp hit
            obtain ⟨x,y⟩ := loc k m; obtain ⟨a,c⟩ := hmem; exact yes ⟨by omega,by omega⟩
          have := rowHit_le_one g q; omega
        simp [contacts,yes,zero] at ih ⊢; exact ih

theorem contacts_marks (gs : List Span) (s : Int) (b : Nat) (xs : List Int) (u : Uniform gs b xs.length) :
    contacts gs (marks s b xs)≤(if xs.count s=0 then 0 else 1) := by
  have h := contacts_uniform gs b xs.length _ u (marks_range s b xs)
  by_cases zero : xs.count s=0
  · have e : marks s b xs=[] := List.length_eq_zero_iff.mp (by simpa using zero)
    simp [zero,e]
  · have e : marks s b xs≠[] := by intro eq; have he := marks_length s b xs; simp [eq] at he; omega
    simpa [e,zero] using h

end DequeSplit
