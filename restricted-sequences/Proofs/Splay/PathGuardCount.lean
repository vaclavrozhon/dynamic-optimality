import Splay.PathNearProjection

namespace DequeSplay.StaticPath
open SplayTree

theorem misses_le_guards {x hi : Nat} (T : BinaryTree Nat) (bst : T.IsBST) (guards : List Nat)
    (outer : ∀k∈T,k<x ∨ hi<k → k∈guards) : misses x hi (descend T x).2≤guards.length := by
  let D:=search_facts x T bst
  let fs:=(descend T x).2
  let bad:=fs.filter (fun f=>(activePiece x hi f).isNone)
  have incl : (bad.map Frame.key).Sublist (fs.map Frame.key) := (List.filter_sublist ..).map _
  have sub : bad.map Frame.key ⊆ guards := by
    intro k hit
    obtain ⟨f,fm,rfl⟩:=List.mem_map.mp hit
    obtain ⟨m,h⟩:=List.mem_filter.mp fm
    apply outer _ (D.keys _ m)
    have dir := D.dirs _ m
    have neq : f.key≠x := by
      cases hd:f.dir with
      | L => exact Nat.ne_of_gt (dir.1 hd)
      | R => exact Nat.ne_of_lt (dir.2 hd)
    by_contra! no
    have range : x<f.key ∧ f.key≤hi := by omega
    simp [activePiece,range] at h
  have len := ((incl.nodup D.unique).subperm sub).length_le
  simpa [misses,bad,fs] using len

end DequeSplay.StaticPath
