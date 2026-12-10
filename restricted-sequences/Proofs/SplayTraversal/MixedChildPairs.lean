import SplayTraversal.PairBlocks
import SplayTraversal.DateFirm

/-! A contiguous block of actual path names strictly on one side of the
source has at most two endpoints unmatched inside the block. Count the
original outer frames lost in genuine same-direction doubles. -/
namespace SplayTraversal.Physical.Mixed
open BinaryTree SplayTree

theorem upper_is_left {t : BinaryTree Nat} (q : Nat) :
    ∀f∈(descend t q).2,q<f.key → f.dir=.L := by
  induction t with
  | nil => simp
  | node k l r il ir =>
    rcases Nat.lt_trichotomy q k with lt|eq|gt
    · rw [descend_node_lt lt]
      intro f fm high
      rcases List.mem_append.mp fm with sub|last
      · exact il _ sub high
      · obtain rfl:=List.mem_singleton.mp last; rfl
    · subst k; simp [descend_node_eq]
    · rw [descend_node_gt gt]
      intro f fm high
      rcases List.mem_append.mp fm with sub|last
      · exact ir _ sub high
      · obtain rfl:=List.mem_singleton.mp last; exact (Nat.lt_asymm gt high).elim

private theorem pair_marks (fs : List (Frame Nat)) (mark : Nat→Bool) (d : Dir)
    (same : ∀f∈fs,mark f.key=true → f.dir=d) :
    pairCount (fs.map (fun f=>mark f.key)) ≤ ((Date.losses fs).filter mark).length := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton f => rfl
  | cons_cons f g fs ih =>
    have rest := ih (fun h hm=>same h (by simp [hm]))
    have fa:=same f List.mem_cons_self
    have ga:=same g (List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases a : mark f.key=true <;> by_cases b : mark g.key=true <;> by_cases eq : f.dir=g.dir <;>
      simp_all [pairCount,Date.losses] <;> omega

private theorem marked_list (xs : List Nat) (mark : Nat→Bool)
    (all : ∀z∈xs,mark z=true) : xs.map mark=List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.replicate_succ,all a List.mem_cons_self,
      ih (fun z m=>all z (List.mem_cons_of_mem _ m))]

theorem block_loss {T : BinaryTree Nat} {v : Nat} (bst : T.IsBST) (has : v∈T)
    (ks : List Nat) (seg : ks <:+: visited T v) (mark : Nat→Bool) (d : Dir)
    (same : ∀f∈(descend T v).2,mark f.key=true → f.dir=d) (source : mark v=false)
    (marked : ∀z∈ks,mark z=true) :
    ks.length ≤ 2*((Date.losses (descend T v).2).filter mark).length+2 := by
  obtain ⟨before,after,eq⟩:=seg
  rw [visited_native bst has] at eq
  let fs:=(descend T v).2
  let bs:=fs.map (fun f=>mark f.key)
  have paired:=pair_marks fs mark d same
  suffices ks.length≤2*pairCount bs+2 by
    dsimp only [bs,fs] at *; omega
  have tr:=congrArg (fun a : List Nat=>a.reverse.map mark) eq
  have rev : ks.reverse.map mark=List.replicate ks.length true := by
    rw [marked_list]
    · simp
    · intro z zm; exact marked z (List.mem_reverse.mp zm)
  have h : after.reverse.map mark ++ List.replicate ks.length true ++ before.reverse.map mark = false::bs := by
    simpa [bs,fs,rev,List.map_map,Function.comp_def,source,List.append_assoc] using tr
  cases rest : after.reverse.map mark with
  | nil =>
    rw [rest] at h
    cases size : ks.length with
    | zero => omega
    | succ k => simp [size,List.replicate_succ] at h
  | cons b pre =>
    rw [rest] at h
    rw [←(List.cons.inj h).2]
    exact block_pairs pre _ _

#print axioms block_loss
end SplayTraversal.Physical.Mixed
