import SplayLaminar.RetainedTop

/-! Genuine off-path subtrees of the maximum-Strahler child path. -/
namespace SplayLaminar.Preorder.Retained
open BinaryTree SplayTree SplayOrdinary Finset Classical
open SplayTraversal.Public (occupied forks_sublist)
noncomputable section

def rankS : Tree → Nat
  | .nil => 0
  | .node _ l r => if rankS l = rankS r then rankS l + 1 else max (rankS l) (rankS r)

def preferred : Tree → Tree
  | .nil => .nil
  | .node k l r => if rankS r ≤ rankS l then .node k (preferred l) .nil
                   else .node k .nil (preferred r)

def offChild (t : Tree) : List Tree := if occupied t then [t] else []

def branches : Tree → List Tree
  | .nil => []
  | .node _ l r => if rankS r ≤ rankS l then offChild r ++ branches l
                   else offChild l ++ branches r

theorem preferred_top (T : Tree) : Top (preferred T) T := by
  induction T with
  | nil => exact .empty _
  | node k l r hl hr =>
    simp only [preferred]
    split
    · exact .grow hl (.empty _)
    · exact .grow (.empty _) hr

theorem preferred_forks (T : Tree) : forksOf (preferred T) = ∅ := by
  induction T with
  | nil => rfl
  | node k l r hl hr =>
    simp only [preferred]
    split
    · simpa [forksOf,SplayTraversal.Public.forks,occupied] using hl
    · simpa [forksOf,SplayTraversal.Public.forks,occupied] using hr

private theorem off_eq {u b : Tree} (h : u ∈ offChild b) : u = b := by
  by_cases live : occupied b = true <;> simpa [offChild,live] using h

theorem branches_rank {T B : Tree} (h : B ∈ branches T) : rankS B < rankS T := by
  induction T with
  | nil => simp [branches] at h
  | node k l r hl hr =>
    simp only [branches] at h
    dsimp only [rankS]
    split at h
    · rename_i choose
      rcases List.mem_append.1 h with off|nested
      · have eq := off_eq off
        rw [eq];split <;> omega
      · have := hl nested
        split <;> omega
    · rename_i choose
      rcases List.mem_append.1 h with off|nested
      · have eq := off_eq off
        rw [eq];split <;> omega
      · have := hr nested
        split <;> omega

theorem branches_bst {T B : Tree} (bt : T.IsBST) (h : B ∈ branches T) : B.IsBST := by
  induction T with
  | nil => simp [branches] at h
  | node k l r hl hr =>
    simp only [branches] at h
    split at h
    · rcases List.mem_append.1 h with off|nested
      · exact (off_eq off) ▸ IsBST_right_of_IsBST bt
      · exact hl (IsBST_left_of_IsBST bt) nested
    · rcases List.mem_append.1 h with off|nested
      · exact (off_eq off) ▸ IsBST_left_of_IsBST bt
      · exact hr (IsBST_right_of_IsBST bt) nested

private theorem fork_card (t : Tree) (h : t.IsBST) : (forksOf t).card = (SplayTraversal.Public.forks t).length := by
  have nd := ((SplayPath.preorder_perm t).nodup_iff.2 ((IsBST_iff_toKeyList_sorted _).1 h).nodup).sublist (forks_sublist t)
  exact List.toFinset_card_of_nodup nd

private theorem off_mass (t : Tree) :
    ((offChild t).map (fun x => (SplayTraversal.Public.forks x).length)).sum ≤ (SplayTraversal.Public.forks t).length := by
  by_cases live : occupied t = true <;> simp [offChild,live]

private theorem raw_mass (T : Tree) :
    ((branches T).map (fun x => (SplayTraversal.Public.forks x).length)).sum ≤ (SplayTraversal.Public.forks T).length := by
  induction T with
  | nil => simp [branches,SplayTraversal.Public.forks]
  | node k l r hl hr =>
    have both : (SplayTraversal.Public.forks l).length+(SplayTraversal.Public.forks r).length ≤ (SplayTraversal.Public.forks (.node k l r)).length := by
      simp only [SplayTraversal.Public.forks];split <;> simp
    rw [branches]
    split <;> simp only [List.map_append,List.sum_append]
    · have := off_mass r;omega
    · have := off_mass l;omega

theorem branches_mass (T : Tree) (bt : T.IsBST) :
    ((branches T).map (fun x => (forksOf x).card)).sum ≤ (forksOf T).card := by
  rw [fork_card T bt]
  have e : (branches T).map (fun x => (forksOf x).card) =
      (branches T).map (fun x => (SplayTraversal.Public.forks x).length) :=
    List.map_congr_left (fun b hm => fork_card b (branches_bst bt hm))
  rw [e]; exact raw_mass T

private theorem list_weight (l : List Tree) (k : Nat) (cap : ∀ b∈l, rankS b≤k) :
    (l.map (fun b => (forksOf b).card * rankS b)).sum ≤
      (l.map (fun b => (forksOf b).card)).sum*k := by
  induction l with
  | nil =>simp
  | cons b rest ih =>
    have head := Nat.mul_le_mul_left (forksOf b).card (cap b (by simp))
    have tail := ih (fun u hu => cap u (by simp [hu]))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

theorem charge (T : Tree) (bt : T.IsBST) :
    (forksOf T).card +
      ((branches T).map (fun B => (forksOf B).card * rankS B)).sum ≤ (forksOf T).card * rankS T := by
  cases T with
  | nil => simp [forksOf,SplayTraversal.Public.forks,branches,rankS]
  | node k l r =>
    let t : Tree := .node k l r
    have positive : 0 < rankS t := by dsimp [t,rankS];split <;> omega
    have cap : ∀b∈branches t, rankS b ≤ rankS t-1 := by
      intro b bm
      have := branches_rank bm
      omega
    have bill := (list_weight (branches t) (rankS t-1) cap).trans
      (Nat.mul_le_mul_right (rankS t-1) (branches_mass t bt))
    have e : rankS t = rankS t-1+1 := by omega
    change (forksOf t).card + _ ≤ (forksOf t).card * rankS t
    calc
      _ ≤ (forksOf t).card + (forksOf t).card * (rankS t-1) := Nat.add_le_add_left bill _
      _ = (forksOf t).card * rankS t := by
        conv_rhs => rw [e,Nat.mul_add]
        omega

#print axioms charge
end
end SplayLaminar.Preorder.Retained
