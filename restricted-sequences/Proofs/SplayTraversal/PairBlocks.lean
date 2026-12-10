module
public import SplayTraversal.SpinePrefix

/-! A contiguous block of low frames leaves at most two boundary
positions outside true low-low pairs, even when bottom-up matching is
offset by arbitrary other path frames. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree

def pairCount : List Bool → Nat
  | a::b::rest => (if a && b then 1 else 0) + pairCount rest
  | _ => 0

private theorem leading_pairs (post : List Bool) (k : Nat) :
    k ≤ 2*pairCount (List.replicate k true++post)+1 := by
  induction k using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more k ih _ =>
    simp [List.replicate_succ,pairCount] at *
    omega

theorem block_pairs (pre post : List Bool) (k : Nat) :
    k ≤ 2*pairCount (pre++List.replicate k true++post)+2 := by
  induction pre using List.twoStepInduction with
  | nil => simpa using Nat.le_trans (leading_pairs post k) (by omega : 2*pairCount (List.replicate k true++post)+1 ≤ _+2)
  | singleton b =>
    cases k with
    | zero => omega
    | succ k =>
      have bound:=leading_pairs post k
      simp [List.replicate_succ,pairCount]
      split <;> omega
  | cons_cons a b pre ih =>
    simp only [List.append_assoc] at ih
    simp [pairCount]
    split <;> omega

theorem lower_is_right {t : BinaryTree Nat} (q : Nat) :
    ∀f∈(descend t q).2,f.key<q → f.dir=.R := by
  induction t with
  | nil => simp
  | node k l r il ir =>
    rcases Nat.lt_trichotomy q k with lt|eq|gt
    · rw [descend_node_lt lt]
      intro f fm low
      rcases List.mem_append.mp fm with sub|last
      · exact il _ sub low
      · obtain rfl:=List.mem_singleton.mp last
        exact False.elim (Nat.lt_asymm lt low)
    · subst k; simp [descend_node_eq]
    · rw [descend_node_gt gt]
      intro f fm low
      rcases List.mem_append.mp fm with sub|last
      · exact ir _ sub low
      · obtain rfl:=List.mem_singleton.mp last; rfl

def flags (c : Nat) (fs : List (Frame Nat)) := fs.map (fun f=>decide (f.key<c))

theorem pair_count_groups (fs : List (Frame Nat)) (c : Nat) (right : ∀f∈fs,f.key<c → f.dir=.R) :
    pairCount (flags c fs)=((groups .R fs).filterMap (lowLoser c)).length := by
  induction fs using List.twoStepInduction with
  | nil => rfl
  | singleton f => rcases f with ⟨d,k,v⟩; cases d <;> rfl
  | cons_cons f g fs ih =>
    obtain ⟨d,a,u⟩:=f
    obtain ⟨e,b,v⟩:=g
    have tail:=ih (fun f m=>right f (by simp [m]))
    have ra:=right ⟨d,a,u⟩ List.mem_cons_self
    have rb:=right ⟨e,b,v⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    cases d <;> cases e <;> by_cases aa : a<c <;> by_cases bb : b<c <;>
      simp [groups,markPair,markSingle,flags,pairCount,List.filterMap_cons,
        lowLoser,aa,bb] at tail ra rb ⊢ <;> omega

theorem native_pair_count {t : BinaryTree Nat} {v c : Nat} (bounded : c≤v) :
    pairCount (flags c (descend t v).2)=(lowRetired t v c).length :=
  pair_count_groups _ _ (fun f m h=>lower_is_right v f m (Nat.lt_of_lt_of_le h bounded))

private theorem true_bits (ks : List Nat) (c : Nat) (low : ∀z∈ks,z<c) :
    ks.map (fun z=>decide (z<c))=List.replicate ks.length true := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    simp [List.replicate_succ,low a List.mem_cons_self,ih (fun z m=>low z (List.mem_cons_of_mem _ m))]

theorem charges_next_left {t : BinaryTree Nat} {x v c c' : Nat} (bst : t.IsBST) (has : x∈t)
    (nextIsKey : v∈splay t x) (left : v<x) (mono : c≤c') (below : c'≤v) :
    (spineWinners t x c).length ≤ 2*(lowRetired (splay t x) v c').length+2 := by
  obtain ⟨rest,eq⟩:=next_left_reads bst has left (Nat.le_trans mono below)
  rw [visited_native (IsBST_splay t x bst) nextIsKey] at eq
  let ks:=spineWinners t x c
  let bs:=flags c' (descend (splay t x) v).2
  have bit (z : Nat) (zm : z∈ks) : z<c' := Nat.lt_of_lt_of_le (winner_small zm) mono
  have trans:=congrArg (fun a : List Nat=>a.reverse.map (fun z=>decide (z<c'))) eq
  change (x::ks)++rest=_ at eq
  have reverse : ks.reverse.map (fun z=>decide (z<c'))=List.replicate ks.length true := by
    simpa using true_bits ks.reverse c' (fun z m=>bit z (List.mem_reverse.mp m))
  have h : rest.reverse.map (fun z=>decide (z<c')) ++ List.replicate ks.length true ++ [decide (x<c')]
        = false::bs := by
    change (fun a : List Nat=>a.reverse.map (fun z=>decide (z<c')))
      ((x::ks)++rest)=_ at trans
    simpa [bs,flags,reverse,List.map_map,Function.comp_def,Nat.not_lt_of_ge below,List.append_assoc] using trans
  rw [←native_pair_count below]
  change ks.length ≤ 2*pairCount bs+2
  cases before : rest.reverse.map (fun z=>decide (z<c')) with
  | nil =>
    rw [before] at h
    cases size : ks.length with
    | zero => omega
    | succ k => simp [size,List.replicate_succ] at h
  | cons b pre =>
    rw [before] at h
    have same:= (List.cons.inj h).2
    rw [←same]
    exact block_pairs pre _ _

#print axioms charges_next_left
end SplayTraversal.Physical
