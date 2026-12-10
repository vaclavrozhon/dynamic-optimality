import Geometry.BranchPacking
import Geometry.BranchSpans

/-! Count local pieces using the binary ranks of the complete tree. The
preference pays the smaller child by its number of genuine branch vertices. -/
namespace DequeSplit

theorem branchPolicy (fs : List Nat) (N : Nat) :
    Policy (BranchSpans.spans fs 0 N) N (BranchSpans.widths fs) where
  total := BranchSpans.widths_sum fs
  localParts b n := BranchSpans.admissible_widths fs b n N
  point b lt := by
    have a := BranchSpans.admissible_widths fs b 1 N (by omega)
    rw [BranchSpans.widths_one] at a; exact a.2.1

namespace Tree

def branchCount : Tree → Nat
  | .nil => 0
  | .node l _ _ r => (if 0<l.size ∧ 0<r.size then 1 else 0) + l.branchCount+r.branchCount

def branchSurplus : Tree → Nat
  | .nil => 0
  | .node l _ _ r => min l.branchCount r.branchCount+l.branchSurplus+r.branchSurplus

def heavyBranch : Tree → Tree
  | .nil => .nil
  | .node l s _ r => .node l.heavyBranch s (decide (l.branchCount≤r.branchCount)) r.heavyBranch

@[simp] theorem heavyBranch_size (T : Tree) : T.heavyBranch.size=T.size := by
  induction T <;> simp_all [heavyBranch,size]

@[simp] theorem heavyBranch_times (T : Tree) : T.heavyBranch.times=T.times := by
  induction T <;> simp_all [heavyBranch,times]

@[simp] theorem heavyBranch_ordered (T : Tree) : T.heavyBranch.ordered↔T.ordered := by
  induction T <;> simp_all [heavyBranch,ordered]

@[simp] theorem heavyBranch_cost (T : Tree) (xs : List Int) : T.heavyBranch.cost xs=T.cost xs := by
  induction T generalizing xs <;> simp_all [heavyBranch,cost]

@[simp] theorem heavyBranch_rows (T : Tree) (xs : List Int) (b : Nat) :
    T.heavyBranch.rows xs b=T.rows xs b := by
  induction T generalizing xs b <;> simp_all [heavyBranch,rows]

@[simp] theorem heavyBranch_ranks (T : Tree) (b : Nat) : T.heavyBranch.branchRanks b=T.branchRanks b := by
  induction T generalizing b <;> simp_all [heavyBranch,branchRanks]

@[simp] theorem branchRanks_length (T : Tree) (b : Nat) : (T.branchRanks b).length=T.branchCount := by
  induction T generalizing b with
  | nil => rfl
  | node l s d r ih jh =>
    simp only [branchRanks,List.length_append,ih,jh,branchCount]
    split <;> simp

theorem branchRanks_range (T : Tree) (b : Nat) : ∀ x∈T.branchRanks b, b≤x ∧ x<b+T.size := by
  induction T generalizing b with
  | nil => simp [branchRanks]
  | node l s d r ih jh =>
    intro x m
    simp only [branchRanks,List.mem_append] at m
    simp only [size]
    rcases m with (m|m)|m
    · split at m
      · simp at m; omega
      · simp at m
    · have a := ih b x m; omega
    · have a := jh (b+l.size+1) x m; omega

def restrict (fs : List Nat) (b e : Nat) : List Nat :=
  fs.filter (fun k=>decide (b≤k ∧ k<e))

theorem inner_restriction (fs : List Nat) {b e l h : Nat} (ll : b≤l) (hh : h≤e) :
    restrict (restrict fs b e) l h=restrict fs l h := by
  induction fs with
  | nil => rfl
  | cons x fs ih =>
    by_cases p : b≤x ∧ x<e
    · by_cases q : l≤x ∧ x<h
      · simp [restrict,p,q] at ih ⊢; exact ih
      · simpa [restrict,p,q] using ih
    · have q : ¬(l≤x ∧ x<h) := by omega
      simpa [restrict,p,q] using ih

theorem subtree_restrictions (l r : Tree) (s : Int) (d : Bool) (b : Nat) :
    let w := (node l s d r).branchRanks b
    restrict w b (b+l.size)=l.branchRanks b ∧
    restrict w (b+l.size+1) (b+l.size+1+r.size)=r.branchRanks (b+l.size+1) := by
  let L := l.branchRanks b
  let R := r.branchRanks (b+l.size+1)
  have lgood : restrict L b (b+l.size)=L := by
    apply List.filter_eq_self.mpr
    intro x m; exact decide_eq_true (l.branchRanks_range b x m)
  have rgood : restrict R (b+l.size+1) (b+l.size+1+r.size)=R := by
    apply List.filter_eq_self.mpr
    intro x m; exact decide_eq_true (r.branchRanks_range _ x m)
  have lr : restrict L (b+l.size+1) (b+l.size+1+r.size)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x m; have h := l.branchRanks_range b x m; simp; omega
  have rl : restrict R b (b+l.size)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x m; have h := r.branchRanks_range (b+l.size+1) x m; simp; omega
  change restrict ((if 0<l.size ∧ 0<r.size then [b+l.size] else [])++L++R) b (b+l.size)=L ∧
    restrict ((if 0<l.size ∧ 0<r.size then [b+l.size] else [])++L++R) (b+l.size+1) (b+l.size+1+r.size)=R
  unfold restrict at *
  split <;> simp only [List.filter_append,lgood,rgood,lr,rl,List.filter_cons,List.filter_nil,
    List.nil_append,List.append_nil,true_and]
  have a : ¬(b≤b+l.size ∧ b+l.size<b+l.size) := by omega
  have c : ¬(b+l.size+1≤b+l.size ∧ b+l.size<b+l.size+1+r.size) := by omega
  simp [c]

private theorem bill_in (fs : List Nat) (T : Tree) (b : Nat)
    (localRanks : restrict fs b (b+T.size)=T.branchRanks b) :
    T.heavyBranch.allPieces (BranchSpans.widths fs) b ≤ 2*T.size+2*T.branchSurplus := by
  induction T generalizing b with
  | nil => simp [heavyBranch,allPieces,size,branchSurplus]
  | node l s d r ih jh =>
    have children := subtree_restrictions l r s d b
    have L : restrict fs b (b+l.size)=l.branchRanks b := by
      rw [←inner_restriction fs (b:=b) (e:=b+(node l s d r).size) (Nat.le_refl _) (by simp [size]; omega),localRanks]
      exact children.1
    have R : restrict fs (b+l.size+1) (b+l.size+1+r.size)=r.branchRanks (b+l.size+1) := by
      rw [←inner_restriction fs (b:=b) (e:=b+(node l s d r).size) (by omega) (by simp [size]; omega),localRanks]
      exact children.2
    have lbound := ih b L
    have rbound := jh (b+l.size+1) R
    have lc := congrArg List.length L
    have rc := congrArg List.length R
    change BranchSpans.count fs b l.size=(l.branchRanks b).length at lc
    change BranchSpans.count fs (b+l.size+1) r.size=(r.branchRanks (b+l.size+1)).length at rc
    have hl := BranchSpans.spans_length fs b l.size
    have hr := BranchSpans.spans_length fs (b+l.size+1) r.size
    rw [lc,branchRanks_length] at hl
    rw [rc,branchRanks_length] at hr
    simp only [heavyBranch,allPieces,heavyBranch_size,size,branchSurplus,BranchSpans.widths,List.length_map]
    by_cases small : l.branchCount≤r.branchCount
    · simp [small,Nat.min_eq_left small]; omega
    · simp [small,Nat.min_eq_right (show r.branchCount≤l.branchCount by omega)]; omega

theorem branch_pieces (T : Tree) (b : Nat) :
    T.heavyBranch.allPieces (BranchSpans.widths (T.branchRanks b)) b ≤ 2*T.size+2*T.branchSurplus := by
  apply bill_in
  apply List.filter_eq_self.mpr
  intro k m; exact decide_eq_true (T.branchRanks_range _ k m)

end Tree
end DequeSplit
