module
public import SplayTraversal.PastUpper

/-! Count the lower frames in ordinary Splay groups. The bottom-up list
of all smaller-than-source keys decreases strictly. Except for the one
group which can straddle a rank cutoff, each low key is either a winner
on the new left daughter's right spine or the loser in a fully low pair. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary

def groupKeys {α : Type} : Group α → List α
  | .single k _ => [k]
  | .paired a _ b _ => [a,b]

def sideKeys {α : Type} (d : Dir) (fs : List (Frame α)) : List α :=
  (fs.filter (fun f=>decide (f.dir=d))).map Frame.key

theorem keys_in_groups {α : Type} (d : Dir) (fs : List (Frame α)) :
    (groups d fs).flatMap groupKeys = sideKeys d fs := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton f => rcases f with ⟨e,k,v⟩; cases d <;> cases e <;> rfl
  | cons_cons f g fs ih =>
    rcases f with ⟨e,a,u⟩
    rcases g with ⟨h,b,v⟩
    cases d <;> cases e <;> cases h <;>
      simp [groups,markPair,markSingle,groupKeys,sideKeys] at ih ⊢ <;> exact ih

private theorem smaller_sorted_keys {t : BinaryTree Nat} (q : Nat) (bst : t.IsBST) :
    (sideKeys .R (descend t q).2).Pairwise (· > ·) ∧
    ∀a∈sideKeys .R (descend t q).2,a∈t := by
  induction t with
  | nil => simp [sideKeys]
  | node k l r il ir =>
    rcases Nat.lt_trichotomy q k with lt|eq|gt
    · rw [descend_node_lt lt]
      obtain ⟨s,mem⟩:=il (IsBST_left_of_IsBST bst)
      have skip : sideKeys .R ((descend l q).2++[⟨.L,k,r⟩])=sideKeys .R (descend l q).2 := by
        simp [sideKeys]
      simp only [skip]
      exact ⟨s,fun a h=>mem_node_iff.mpr (.inr (.inl (mem a h)))⟩
    · subst k; simp [descend_node_eq,sideKeys]
    · rw [descend_node_gt gt]
      obtain ⟨s,mem⟩:=ir (IsBST_right_of_IsBST bst)
      have add : sideKeys .R ((descend r q).2++[⟨.R,k,l⟩])=sideKeys .R (descend r q).2++[k] := by
        simp [sideKeys]
      simp only [add]
      constructor
      · exact List.pairwise_append.mpr ⟨s,by simp,by
          intro a am z zm
          obtain rfl:=List.mem_singleton.mp zm
          exact gt_of_IsBST_right _ _ _ bst (mem a am)⟩
      · intro a am
        rcases List.mem_append.mp am with am|am
        · exact mem_node_iff.mpr (.inr (.inr (mem a am)))
        · obtain rfl:=List.mem_singleton.mp am;exact Mem.here

theorem smaller_groups_sorted {t : BinaryTree Nat} (q : Nat) (bst : t.IsBST) :
    ((groups .R (descend t q).2).flatMap groupKeys).Pairwise (· > ·) := by
  rw [keys_in_groups]; exact (smaller_sorted_keys q bst).1

def lowWinners (c : Nat) (gs : List (Group Nat)) := (gs.map Group.winner).filter (· < c)

def lowLoser (c : Nat) : Group Nat → Option Nat
  | .single _ _ => none
  | .paired a _ b _ => if a<c ∧ b<c then some b else none

def cross (c : Nat) : Group Nat → Nat
  | .single _ _ => 0
  | .paired a _ b _ => if c≤a ∧ b<c then 1 else 0

theorem low_balance (c : Nat) (gs : List (Group Nat)) :
    ((gs.flatMap groupKeys).filter (· < c)).length =
      (lowWinners c gs).length+(gs.filterMap (lowLoser c)).length+(gs.map (cross c)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | single k u =>
      by_cases h : k<c <;> simp [groupKeys,lowWinners,Group.winner,List.filterMap_cons,lowLoser,cross,h] at ih ⊢ <;> omega
    | paired a u b v =>
      by_cases ha : a<c <;> by_cases hb : b<c <;>
        simp [groupKeys,lowWinners,Group.winner,List.filterMap_cons,lowLoser,cross,ha,hb,Nat.le_of_not_gt, Nat.not_le_of_gt] at ih ⊢ <;> omega

private theorem no_cross (c : Nat) (gs : List (Group Nat))
    (small : ∀a∈gs.flatMap groupKeys,a<c) : (gs.map (cross c)).sum=0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have rest:=ih (fun a am=>small a (List.mem_append_right _ am))
    cases g with
    | single => simp [cross,rest]
    | paired a u b v =>
      have ha : a<c := small a (by simp [groupKeys])
      simp [cross,rest,Nat.not_le_of_gt ha]

theorem crossings_le_one (c : Nat) (gs : List (Group Nat))
    (sorted : (gs.flatMap groupKeys).Pairwise (· > ·)) : (gs.map (cross c)).sum≤1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons] at sorted
    obtain ⟨_,tail,after⟩:=List.pairwise_append.mp sorted
    cases g with
    | single => simpa [cross] using ih tail
    | paired a u b v =>
      by_cases h : c≤a ∧ b<c
      · have small:=no_cross c gs (fun z zm=>Nat.lt_trans (after b (by simp [groupKeys]) z zm) h.2)
        simp [cross,h,small]
      · simpa [cross,h] using ih tail

#print axioms smaller_groups_sorted
#print axioms low_balance
#print axioms crossings_le_one
end SplayTraversal.Physical
