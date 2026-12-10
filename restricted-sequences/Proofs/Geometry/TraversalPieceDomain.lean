import Geometry.TraversalRankShape
import Geometry.TraversalPieceCells

/-! Recovery of a subtree's actual inherited profile and its exact requested
rows. Both keys in every pair are in the original dictionary coordinates. -/
namespace DequeSplit
open BinaryTree SplayTree SplayOrdinary DequeHeights
open SplayLaminar.Preorder.Retained (Top forksOf)
open SplayTraversal.Public (occupied forks)

def Tree.pivotRows (T : Tree) (C : Ceilings) (hs : List Int) (b : Nat) :=
  (T.preorder b).zip (T.genRows C hs b)

theorem Tree.pivotRows_node (l r : Tree) (s : Int) (dir : Bool) (C : Ceilings)
    (L R : List Int) (x : Int) (b : Nat) (n : L.length=l.size) :
    (node l s dir r).pivotRows C (L++x::R) b =
    let p:=b+l.size
    let ls:=scanBack s (min (C.left p) x) L
    let rs:=scanFrom s (min (C.right p) x) R
    (p,marks s b (ls++s::rs))::(l.pivotRows C ls b++r.pivotRows C rs (p+1)) := by
  simp only [pivotRows,genRows_split _ _ _ _ _ _ _ _ _ n,preorder,List.zip_cons_cons]
  rw [List.zip_append (by simp)]

theorem Tree.pivotRows_range {T : Tree} {C hs b u row} (hit : (u,row)∈T.pivotRows C hs b) :
    b≤u ∧ u<b+T.size := T.preorder_range b _ (List.of_mem_zip hit).1

namespace Fringe.Cut

theorem occupied_rankTop (F : Cut) (b : Nat) : occupied (F.rankTop b)=decide (0<F.high.size) := by
  cases F <;> simp [occupied,rankTop,high,Tree.size]

theorem rankTop_forkLength (F : Cut) (b : Nat) : (forks (F.rankTop b)).length=F.high.branchCount := by
  induction F generalizing b with
  | empty | port => rfl
  | node l s d r il ir =>
    simp only [rankTop,forks,occupied_rankTop,high,Tree.branchCount]
    by_cases a:0<l.high.size <;> by_cases c:0<r.high.size <;> simp [a,c,il,ir] <;> omega

theorem rankTop_forks (F : Cut) (b : Nat) : (forksOf (F.rankTop b)).card=F.high.branchCount := by
  have bst := (rankTop_top F b).ordered (F.fine.rankShape_bst b)
  have nd := ((SplayPath.preorder_perm _).nodup_iff.2 ((IsBST_iff_toKeyList_sorted _).1 bst).nodup).sublist (SplayTraversal.Public.forks_sublist _)
  exact (List.toFinset_card_of_nodup nd).trans (rankTop_forkLength F b)

theorem keptRows_length (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) :
    (F.keptRows C xs b).length=F.high.size := by
  induction F generalizing xs b <;> simp_all [keptRows,high,Tree.size] <;> omega

def keptPivotRows (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) :=
   (F.requests b).zip (F.keptRows C xs b)

theorem keptPivotRows_node (l r : Cut) (s : Int) (d : Bool) (C : Ceilings)
    (L R : List Int) (x : Int) (b : Nat) (n : L.length=l.fine.size) :
    (node l s d r).keptPivotRows C (L++x::R) b =
    let p:=b+l.fine.size
    let ls:=scanBack s (min (C.left p) x) L
    let rs:=scanFrom s (min (C.right p) x) R
    (p,marks s b (ls++s::rs))::(l.keptPivotRows C ls b++r.keptPivotRows C rs (p+1)) := by
  simp only [keptPivotRows,keptRows,requests,List.zip_cons_cons]
  rw [List.zip_append (by rw [requests_length,keptRows_length])]
  simp [←n]

theorem retain_pair (F : Cut) (C : Ceilings) (hs : List Int) (b u : Nat) (row : List Nat)
    (dim : hs.length=F.fine.size) (source : u∈F.rankTop b)
    (hit : (u,row)∈F.fine.pivotRows C hs b) : (u,row)∈F.keptPivotRows C hs b := by
  induction F generalizing hs b with
  | empty | port => exact (BinaryTree.not_mem_nil _ source).elim
  | node l s d r il ir =>
    obtain ⟨L,x,R,rfl,nl,nr⟩:=dimensions hs _ _ dim
    rw [keptPivotRows_node _ _ _ _ _ _ _ _ _ nl]
    rw [fine,Tree.pivotRows_node _ _ _ _ _ _ _ _ _ nl] at hit
    dsimp only at hit ⊢
    rcases List.mem_cons.1 hit with eq|rest
    · exact .head _ |> (eq ▸ ·)
    · rcases List.mem_append.1 rest with lh|rh
      · have ur:=Tree.pivotRows_range lh
        have own : u∈l.rankTop b:=by
          rcases BinaryTree.mem_node_iff.1 source with e|left|right
          · omega
          · exact left
          · have :=(r.fine.rankShape_mem _ _).1 ((rankTop_top r _).retains right);omega
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (il _ _ (by simpa [scanBack] using nl) own lh))
      · have ur:=Tree.pivotRows_range rh
        have own : u∈r.rankTop (b+l.fine.size+1):=by
          rcases BinaryTree.mem_node_iff.1 source with e|left|right
          · omega
          · have :=(l.fine.rankShape_mem _ _).1 ((rankTop_top l _).retains left);omega
          · exact right
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (ir _ _ (by simpa using nr) own rh))

end Fringe.Cut

/-- Restrict a true physical execution to one complete query subtree. -/
theorem Tree.subtree_profile (T : Tree) (C : Ceilings) (hs : List Int) (b : Nat) (U : BinaryTree Nat)
    (dim : hs.length=T.size) (ord : T.ordered) (fresh : T.Fresh hs) (sub : WholeSubtree U (T.rankShape b)) :
    ∃ (V : Tree) (a : Nat) (ys : List Int), V.rankShape a=U ∧ ys.length=V.size ∧ V.ordered ∧ V.Fresh ys ∧
      ∀u∈U,∀row,(u,row)∈T.pivotRows C hs b→(u,row)∈V.pivotRows C ys a := by
  induction T generalizing hs b U with
  | nil =>
    cases sub
    exact ⟨.nil,b,hs,rfl,dim,ord,fresh,by simp⟩
  | node l s d r il ir =>
    obtain ⟨L,x,R,rfl,nl,nr⟩:=Fringe.Cut.dimensions hs _ _ dim
    let p:=b+l.size
    let ls:=scanBack s (min (C.left p) x) L
    let rs:=scanFrom s (min (C.right p) x) R
    have old:=fresh s (by simp [times])
    have fl : ∀w∈L,w<s:=fun w m=>old w (by simp [m])
    have fr : ∀w∈R,w<s:=fun w m=>old w (by simp [m])
    have hl : ∀t∈l.times,s<t:=fun t m=>ord.1 t (List.mem_append_left _ m)
    have hr : ∀t∈r.times,s<t:=fun t m=>ord.1 t (List.mem_append_right _ m)
    cases sub with
    | root => exact ⟨_,b,_,rfl,dim,ord,fresh,fun _ _ _ h=>h⟩
    | left inside =>
      obtain ⟨V,a,ys,vshape,len,vo,vf,lift⟩:=il ls b _ (by simpa [ls,scanBack] using nl)
        ord.2.1 (Fringe.Cut.after_fresh_back fl hl) inside
      refine ⟨V,a,ys,vshape,len,vo,vf,?_⟩
      intro u um row m
      apply lift u um
      have pos:=(l.rankShape_mem b u).mp (inside.key_mem um)
      rw [pivotRows_node _ _ _ _ _ _ _ _ _ nl] at m
      rcases List.mem_cons.1 m with eq|rest
      · have :=congrArg Prod.fst eq;simp at this;omega
      · rcases List.mem_append.1 rest with lm|rm
        · exact lm
        · have :=Tree.pivotRows_range rm;omega
    | right inside =>
      obtain ⟨V,a,ys,vshape,len,vo,vf,lift⟩:=ir rs (p+1) _ (by simpa [rs] using nr)
        ord.2.2 (Fringe.Cut.after_fresh fr hr) inside
      refine ⟨V,a,ys,vshape,len,vo,vf,?_⟩
      intro u um row m
      apply lift u um
      have pos:=(r.rankShape_mem _ u).mp (inside.key_mem um)
      rw [pivotRows_node _ _ _ _ _ _ _ _ _ nl] at m
      rcases List.mem_cons.1 m with eq|rest
      · have :=congrArg Prod.fst eq;simp at this;omega
      · rcases List.mem_append.1 rest with lm|rm
        · have :=Tree.pivotRows_range lm;omega
        · exact rm

end DequeSplit
