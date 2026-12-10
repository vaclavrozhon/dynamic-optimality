import SplayTraversal.GapPotential
import Mathlib.Tactic

/-! Each complete pair outside the fork between the query path and
the external gap debits one old color change when its colors differ.
Only the pair that crosses this fork can see the opposite side payload. -/
namespace SplayTraversal.Physical.Gap
open SplayTree BinaryTree

private def Bill (b : Nat) (old arm : BinaryTree Nat) (cost : Nat) :=
  (∀p,cost+alternations b false arm ≤ alternations b p old+8) ∧
  (High b old → cost=0 ∧ High b arm)

private theorem inner_mem {t : BinaryTree Nat} {x : Nat} (m : x∈t) (f : Frame Nat) : x∈f.attach t := by
  obtain ⟨d,k,v⟩:=f
  cases d
  · exact Mem.left m
  · exact Mem.right m

private theorem inner_bst {t : BinaryTree Nat} (f : Frame Nat) (bst : (f.attach t).IsBST) : t.IsBST := by
  obtain ⟨d,k,v⟩:=f
  cases d
  · exact IsBST_left_of_IsBST bst
  · exact IsBST_right_of_IsBST bst

private theorem inner_order {t : BinaryTree Nat} {x : Nat} (f : Frame Nat)
    (bst : (f.attach t).IsBST) (m : x∈t) :
    (f.dir=.L → x<f.key) ∧ (f.dir=.R → f.key<x) := by
  obtain ⟨d,k,v⟩:=f
  cases d
  · exact ⟨fun _=>lt_of_IsBST_left _ _ _ bst m,by simp⟩
  · exact ⟨by simp,fun _=>gt_of_IsBST_right _ _ _ bst m⟩

private theorem reassemble_bst {t : BinaryTree Nat} (fs : List (Frame Nat))
    (bst : (reassemble t fs).IsBST) : t.IsBST := by
  induction fs generalizing t with
  | nil => exact bst
  | cons f fs ih=> exact inner_bst f (ih bst)

private def price (b : Nat) (f g : Frame Nat) := if (f.key<b ↔ g.key<b) then 0 else 1

private theorem pair {b x cost : Nat} (bx : b≤x) (t arm : BinaryTree Nat) (f g : Frame Nat)
    (bst : (g.attach (f.attach t)).IsBST) (m : x∈t) (B : Bill b t arm cost) :
    Bill b (g.attach (f.attach t)) ((markPair .R f g).foldl (place .R) arm)
      (cost+price b f g) := by
  have ob := inner_bst g bst
  have fm := inner_order f ob m
  have gm := inner_order g bst (inner_mem m f)
  have fa : f.dir=.R → b≤f.key → High b t :=
    fun d high z zm=>high.trans ((inner_order f ob zm).2 d).le
  have ga : g.dir=.R → b≤g.key → High b t :=
    fun d high z zm=>high.trans ((inner_order g bst (inner_mem zm f)).2 d).le
  obtain ⟨df,a,u⟩:=f
  obtain ⟨dg,k,v⟩:=g
  obtain ⟨B0,B1⟩:=B
  constructor
  · intro p
    have oldL:=B0 false
    have oldH:=B0 true
    have hf (d : df=.R) (h : b≤a) : cost=0 ∧ alternations b false arm ≤ 1 := by
      obtain ⟨n,hi⟩:=B1 (fa d h)
      exact ⟨n, (change_input b arm false true).trans_eq (by rw [high_zero hi])⟩
    have hg (d : dg=.R) (h : b≤k) : cost=0 ∧ alternations b false arm ≤ 1 := by
      obtain ⟨n,hi⟩:=B1 (ga d h)
      exact ⟨n,(change_input b arm false true).trans_eq (by rw [high_zero hi])⟩
    have u0 := change_input b u false true
    have u1 := change_input b u true false
    have v0 := change_input b v false true
    have v1 := change_input b v true false
    cases df <;> cases dg <;> cases p <;> by_cases ak : a<b <;> by_cases kz : k<b <;>
      simp [price,markPair,markSingle,place,oriented,Frame.attach,alternations,ak,kz] at fm gm hf hg ⊢ <;>
      omega
  · intro hi
    have ht : High b t:=fun z zm=>hi z (inner_mem (inner_mem zm _) _)
    obtain ⟨zero,old⟩:=B1 ht
    cases df <;> cases dg <;>
      simp [price,markPair,markSingle,place,oriented,Frame.attach,high_node,zero] at hi ⊢ <;>
      simp_all [Nat.not_lt_of_ge]


private theorem single {b x cost : Nat} (bx : b≤x) (t arm : BinaryTree Nat) (f : Frame Nat)
    (bst : (f.attach t).IsBST) (m : x∈t) (B : Bill b t arm cost) :
    cost+alternations b false ((markSingle .R f).foldl (place .R) arm) ≤ alternations b true (f.attach t)+8 := by
  have fm:=inner_order f bst m
  have high (d : f.dir=.R) (k : b≤f.key) : cost=0 :=
    (B.2 (fun z zm=>k.trans ((inner_order f bst zm).2 d).le)).1
  have oldL:=B.1 false
  have oldH:=B.1 true
  obtain ⟨d,a,u⟩:=f
  cases d <;> by_cases ab : a<b <;> simp [markSingle,place,oriented,Frame.attach,alternations,ab] at fm high ⊢ <;> omega

private theorem accumulate {b x : Nat} (bx : b≤x) (fs : List (Frame Nat))
    (t arm : BinaryTree Nat) (cost : Nat) (bst : (reassemble t fs).IsBST) (m : x∈t)
    (B : Bill b t arm cost) :
    cost+mixed b fs+alternations b false (assemble .R arm fs) ≤ alternations b true (reassemble t fs)+8 := by
  induction fs using List.twoStepInduction generalizing t arm cost with
  | nil => simpa [mixed,assemble,groups] using B.1 true
  | singleton f => simpa [mixed,assemble,groups] using single bx t arm f bst m B
  | cons_cons f g fs ih =>
    have ob:=reassemble_bst fs bst
    have outer:=pair bx t arm f g ob m B
    have tail:=ih _ _ _ bst (inner_mem (inner_mem m f) g) outer
    simpa [mixed,assemble,groups,List.foldl_append,price,Nat.add_assoc] using tail

/-- A fixed lower cut accounts for mixed pairs on a genuine bottom-up search
to its high side. The cut is immediately before b in rank order. -/
theorem row_mixed {t : BinaryTree Nat} {x b : Nat} (bst : t.IsBST) (has : x∈t) (bx : b≤x) :
    mixed b (descend t x).2 + alternations b true (splay t x) ≤ alternations b true t + 9 := by
  obtain ⟨L,U,atX⟩:=descend_contains' t x bst has
  rcases path : descend t x with ⟨s,fs⟩
  rw [path] at atX
  change s=.node x L U at atX
  subst s
  have rebuilt:=descend_preserves_tree t x
  rw [path] at rebuilt
  change reassemble (.node x L U) fs=t at rebuilt
  have start : Bill b (.node x L U) L 0 := by
    constructor
    · intro p
      have swap:=change_input b L false true
      cases p <;> simp [alternations,Nat.not_lt_of_ge bx] <;> omega
    · intro h;exact ⟨rfl,(high_node.1 h).2.1⟩
  have body:=accumulate bx fs _ _ 0 (rebuilt ▸ bst) Mem.here start
  rw [rebuilt] at body
  have diff:=change_input b (assemble .R L fs) true false
  simp [splay,path,splayUp_groups,alternations,Nat.not_lt_of_ge bx]
  omega

#print axioms row_mixed
end SplayTraversal.Physical.Gap
