module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

/-! Disjoint two-symbol formations in a rectangular incidence matrix.
Columns may use any linearly ordered type; the support of each axis is
explicit and finite. -/
@[expose] public section
namespace TraversalDS
open Classical Finset
noncomputable section

structure Matrix (β : Type) where
  names : Finset Int
  cols : Finset β
  hit : Int → β → Prop

namespace Matrix
variable {β : Type} [LinearOrder β] (M : Matrix β)

def colNames (c : β) := M.names.filter (fun x=>M.hit x c)
def rowCols (x : Int) := M.cols.filter (M.hit x)
def mass := ∑ c ∈ M.cols, (M.colNames c).card

def restrict (xs : Finset Int) (cs : Finset β) : Matrix β := ⟨xs,cs,M.hit⟩

def Cell (x : Int) (c : β) := x∈M.names ∧ c∈M.cols ∧ M.hit x c

def Before (p q : β×β) := max p.1 p.2 < min q.1 q.2

def Word (x y : Int) (w : List (β×β)) :=
  w.Pairwise Before ∧ ∀p∈w, M.Cell x p.1 ∧ M.Cell y p.2

def Safe (k : Nat) := ∀x y : Int,x≠y → ∀w,M.Word x y w → w.length<k

theorem before_iff {a b c d : β} :
    Before (a,b) (c,d) ↔ a<c ∧ a<d ∧ b<c ∧ b<d := by
  simp only [Before,lt_min_iff,max_lt_iff];tauto

theorem cell_restrict {xs : Finset Int} {cs : Finset β} {x : Int} {c : β} :
    (M.restrict xs cs).Cell x c ↔ x∈xs ∧ c∈cs ∧ M.hit x c := Iff.rfl

theorem safe_restrict {k : Nat} (h : M.Safe k) {xs : Finset Int} {cs : Finset β}
    (xsub : xs⊆M.names) (csub : cs⊆M.cols) : (M.restrict xs cs).Safe k := by
  intro x y ne w hw
  apply h x y ne w
  refine ⟨hw.1,?_⟩
  intro p mp
  have ⟨⟨xmem,xc,xh⟩,⟨ymem,yc,yh⟩⟩ := hw.2 p mp
  exact ⟨⟨xsub xmem,csub xc,xh⟩,⟨xsub ymem,csub yc,yh⟩⟩

theorem safe_mono {k j : Nat} (hk : M.Safe k) (le : k≤j) : M.Safe j :=
  fun x y ne w h=>Nat.lt_of_lt_of_le (hk x y ne w h) le

theorem cover_mass {K : Nat} (h : ∀c∈M.cols,(M.colNames c).card≤K) : M.mass≤K*M.cols.card := by
  unfold mass
  have q := Finset.sum_le_sum h
  simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm] using q

theorem mass_row : M.mass = ∑x∈M.names,(M.rowCols x).card := by
  simp only [mass,colNames,rowCols,Finset.card_filter]
  rw [Finset.sum_comm]

theorem row_count_le (P : Int→β→Prop) (K : Nat)
    (row : ∀x∈M.names,(M.cols.filter (P x)).card≤K) :
    (∑c∈M.cols,(M.names.filter (fun x=>P x c)).card) ≤ K*M.names.card := by
  let T : Matrix β := ⟨M.names,M.cols,P⟩
  have changeAxis := T.mass_row
  change (∑c∈M.cols,(M.names.filter (fun x=>P x c)).card) =
    ∑x∈M.names,(M.cols.filter (P x)).card at changeAxis
  rw [changeAxis]
  simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm] using Finset.sum_le_sum row

def Earlier (x : Int) (c : β) := ∃d∈M.cols,d<c ∧ M.hit x d
def Later (x : Int) (c : β) := ∃d∈M.cols,c<d ∧ M.hit x d

def First (x : Int) (c : β) := M.hit x c ∧ ¬M.Earlier x c
def Last (x : Int) (c : β) := M.hit x c ∧ ¬M.Later x c
def Interior (x : Int) (c : β) := M.hit x c ∧ M.Earlier x c ∧ M.Later x c

private theorem one (s : Finset α) (h : ∀a∈s,∀b∈s,a=b) : s.card≤1 := by
  exact Finset.card_le_one.mpr h

private theorem first_one (x : Int) :
    (M.cols.filter (M.First x)).card≤1 := by
  apply one
  intro c mc d md
  obtain ⟨cc,ch,no⟩ := Finset.mem_filter.mp mc
  obtain ⟨dc,dh,none⟩ := Finset.mem_filter.mp md
  rcases lt_trichotomy c d with lt|eq|lt
  · exact False.elim (none ⟨c,cc,lt,ch⟩)
  · exact eq
  · exact False.elim (no ⟨d,dc,lt,dh⟩)

private theorem last_one (x : Int) :
    (M.cols.filter (M.Last x)).card≤1 := by
  apply one
  intro c mc d md
  obtain ⟨cc,ch,no⟩ := Finset.mem_filter.mp mc
  obtain ⟨dc,dh,none⟩ := Finset.mem_filter.mp md
  rcases lt_trichotomy c d with lt|eq|lt
  · exact False.elim (no ⟨d,dc,lt,dh⟩)
  · exact eq
  · exact False.elim (none ⟨c,cc,lt,ch⟩)

private theorem middle_one (h : M.Safe 3) (c : β) (mc : c∈M.cols) :
    (M.names.filter (fun x=>M.Interior x c)).card≤1 := by
  apply one
  intro x mx y my
  by_contra ne
  obtain ⟨xm,xh,⟨a,ac,al,ah⟩,b,bc,bl,bh⟩ := Finset.mem_filter.mp mx
  obtain ⟨ym,yh,⟨d,dc,dl,dh⟩,e,ec,el,eh⟩ := Finset.mem_filter.mp my
  let w : List (β×β) := [(a,d),(c,c),(b,e)]
  have earlier : Before (a,d) (b,e) := before_iff.mpr ⟨al.trans bl,al.trans el,dl.trans bl,dl.trans el⟩
  have formed : M.Word x y w := by
    refine ⟨?_,?_⟩
    · dsimp only [w]
      apply List.Pairwise.cons
      · intro z hz;simp at hz
        rcases hz with rfl|rfl
        · exact before_iff.mpr ⟨al,al,dl,dl⟩
        · exact earlier
      · apply List.Pairwise.cons
        · intro z hz; obtain rfl := List.mem_singleton.mp hz
          exact before_iff.mpr ⟨bl,el,bl,el⟩
        · simp
    · intro p mp
      simp [w] at mp
      rcases mp with rfl|rfl|rfl
      · exact ⟨⟨xm,ac,ah⟩,⟨ym,dc,dh⟩⟩
      · exact ⟨⟨xm,mc,xh⟩,⟨ym,mc,yh⟩⟩
      · exact ⟨⟨xm,bc,bh⟩,⟨ym,ec,eh⟩⟩
  have bad := h x y ne w formed
  simp [w] at bad

theorem three (h : M.Safe 3) : M.mass≤2*M.names.card+M.cols.card := by
  let F := M.First
  let L := M.Last
  let I := M.Interior
  have first := M.row_count_le F 1 (fun x _=>M.first_one x)
  have last := M.row_count_le L 1 (fun x _=>M.last_one x)
  have inside := Finset.sum_le_sum (fun c (mc : c∈M.cols)=> M.middle_one h c mc)
  have bound := Finset.sum_le_sum (s:=M.cols) (fun c (_ : c∈M.cols)=>show
    (M.colNames c).card ≤ (M.names.filter (fun x=>F x c)).card+
      (M.names.filter (fun x=>L x c)).card+(M.names.filter (fun x=>I x c)).card from by
    have sub : M.colNames c⊆ (M.names.filter (fun x=>F x c))∪(M.names.filter (fun x=>L x c))∪
      (M.names.filter (fun x=>I x c)) := by
      intro x mem; obtain ⟨xm,hit⟩ := Finset.mem_filter.mp mem
      simp only [Finset.mem_union,Finset.mem_filter,F,L,I,First,Last,Interior];tauto
    exact Nat.le_trans (Finset.card_le_card sub) (Nat.le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)))
  simp only [Finset.sum_add_distrib] at bound
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one,Nat.one_mul] at first last inside
  change (∑c∈M.cols,(M.names.filter (fun x=>I x c)).card)≤M.cols.card at inside
  unfold mass
  omega

#print axioms three
end Matrix
end
end TraversalDS
