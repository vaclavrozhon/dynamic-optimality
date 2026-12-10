import Splay.PathCost
import Splay.PathLedger
import Splay.PathHighRow

namespace DequeSplay.StaticPath
open SplayTree SplaySearch Relaxed RootPreparation

def countLeft : List (End×Nat)→Nat
  | []=>0
  | (.left,_)::w=>countLeft w+1
  | (.right,_)::w=>countLeft w

theorem countLeft_le (w : List (End×Nat)) : countLeft w≤w.length := by
  induction w with
  | nil=>rfl
  | cons a w ih=>rcases a with ⟨_ | _,x⟩ <;> simp [countLeft] <;> omega

def guards (g h : Option Nat) := g.toList++h.toList

private theorem guards_small (g h : Option Nat) : (guards g h).length≤2 := by
  cases g <;> cases h <;> simp [guards]

private theorem guards_cover {s T : BinaryTree Nat} {g h : Option Nat} {r : List Nat}
    (A : Active s T g r h) (lo : Nat) (ranks : r=List.range' lo r.length) :
    ∀k∈s,k<lo ∨ lo+r.length-1<k → k∈guards g h := by
  intro k mem away
  have all:=BinaryTree.mem_iff_mem_toKeyList.mp mem
  rw [A.inorder] at all
  simp only [List.mem_append] at all
  rcases all with (gl|core)|gr
  · exact List.mem_append_left _ gl
  · rw [ranks] at core
    obtain ⟨i,lt,e⟩:=List.mem_range'.mp core
    simp at e
    omega
  · exact List.mem_append_right _ gr

theorem chronological {N cut : Nat} (cap : cut<N)
    {s T : BinaryTree Nat} {gl gr : Option Nat} {r : List Nat} {w : List (End×Nat)}
    (run : SkeletonRun s T gl r gr w) (start : Nat) (positive : 0<start)
    (ranks : r=List.range' start r.length) (full : w.length=r.length)
    (pivot : cut=start-1+countLeft w) (b : ∀k∈s,k≤N) :
    let pre:=clip start (start+r.length-1) s
    Ledger 4 10 (below cut pre) (aboveFlip cut (N-·) pre) w.length (visits T w) := by
  induction run generalizing start with
  | @done s T gl r gr A =>
    have len : r.length=0 := by simpa using full.symm
    simp [len,clip_void (show start-1<start by omega),below,aboveFlip,visits,Ledger.nil]
  | @left s T a b' gl x r gr w A frames root _ ih =>
    have names : x::r = start::List.range' (start+1) r.length := by simpa [List.range'_succ] using ranks
    obtain ⟨xe,tail⟩:=List.cons.inj names
    subst x
    have sx : start∈s := BinaryTree.mem_iff_mem_toKeyList.mpr (by rw [A.inorder];simp)
    have cl:=countLeft_le w
    have wl:w.length=r.length := by simpa using full
    have sc:start≤cut := by simp [countLeft] at pivot;omega
    have nx:cut=(start+1)-1+countLeft w := by simp [countLeft] at pivot ⊢;omega
    have save:=splay_bounded s b start
    rw [root] at save
    have nextbound : ∀k∈(.node start .nil b' : BinaryTree Nat),k≤N := by
      intro k km
      rcases BinaryTree.mem_node_iff.mp km with eq|nm|bm
      · exact eq ▸ save _ .here
      · simp at nm
      · exact save _ (BinaryTree.mem_node_iff.mpr (.inr (.inr bm)))
    have remainder:=ih (start+1) (by omega) tail wl nx nextbound
    let hi:=start+r.length
    have hcur:start+(start::r).length-1=hi := by simp [hi]
    have hrest:start+1+r.length-1=hi := by omega
    have outside:=guards_cover A start ranks
    rw [hcur] at outside
    obtain ⟨fee,L,R,cost⟩:=low_row (hi:=hi) s A.bst sx (by dsimp [hi];omega) sc (N-·) _ (guards_small gl gr) outside
    dsimp only at remainder ⊢
    rw [hrest] at remainder
    have state : clip (start+1) hi (splay s start)=clip (start+1) hi (.node start .nil b') := by simp [root,clip]
    rw [←state] at remainder
    simp only [List.length_cons,visits,←frames]
    apply Ledger.cons L R _ remainder
    simpa using cost
  | @right s T a b' gl x r gr w A frames root _ ih =>
    have names : r++[x]=List.range' start r.length++[start+r.length] := by
      simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,List.range'_1_concat] using ranks
    obtain ⟨tail,xe⟩:=List.append_inj' names (by simp)
    have xval : x=start+r.length := List.singleton_inj.mp xe
    have sx : x∈s := BinaryTree.mem_iff_mem_toKeyList.mpr (by rw [A.inorder];simp)
    have cl:=countLeft_le w
    have wl:w.length=r.length := by simp at full;exact full
    have ch:cut<x := by simp [countLeft] at pivot;omega
    have nx:cut=start-1+countLeft w := pivot
    have save:=splay_bounded s b x
    rw [root] at save
    have nextbound : ∀k∈(.node x a .nil : BinaryTree Nat),k≤N := by
      intro k km
      rcases BinaryTree.mem_node_iff.mp km with eq|am|nm
      · exact eq ▸ save _ .here
      · exact save _ (BinaryTree.mem_node_iff.mpr (.inr (.inl am)))
      · simp at nm
    have remainder:=ih start positive tail wl nx nextbound
    have hcur:start+(r++[x]).length-1=x := by simp;omega
    have hrest:start+r.length-1=x-1 := by omega
    have outside:=guards_cover A start ranks
    rw [hcur] at outside
    obtain ⟨fee,L,R,cost⟩:=high_row (lo:=start) (cut:=cut) s A.bst sx (by omega) (by omega) (b _ sx) cap ch b _ (guards_small gl gr) outside
    dsimp only at remainder ⊢
    rw [hrest] at remainder
    have state : clip start (x-1) (splay s x)=clip start (x-1) (.node x a .nil) := by
      simp [root,clip,show ¬x<start by omega,show x-1<x by omega]
    rw [←state] at remainder
    simp only [hcur,List.length_cons,visits,←frames]
    apply Ledger.cons L R _ remainder
    simpa using cost

end DequeSplay.StaticPath
