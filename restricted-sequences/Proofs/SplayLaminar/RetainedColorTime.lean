import SplayLaminar.RetainedColorFirst

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
open SplayLaminar.Packet
noncomputable section
variable {n:Nat}

def periodSum (F:Fin n→Nat) (W:Finset (Fin n)) (a b:Fin (n+1)) := ∑i∈during a b ∩ W,F i

theorem clipped_period (F:Fin n→Nat) (l h A B:Fin (n+1)) (t price:Nat)
    (localPrice:∀a b:Fin (n+1),a≤b→l≤a→b≤h→during a b⊆during A B→t*(∑i∈during a b,F i)≤price) :
    t*periodSum F (during A B) l h≤price := by
  let lo:=max l A
  let hi:=min h B
  have same:during l h∩during A B=during lo hi:=by
    ext i
    simp only [mem_inter,during_mem,lo,hi,Fin.val_max,Fin.val_min,max_le_iff,lt_min_iff]
    tauto
  unfold periodSum
  rw [same]
  by_cases ab:lo≤hi
  · apply localPrice lo hi ab (le_max_left ..) (min_le_left ..)
    intro i im
    rw [←same] at im
    exact (mem_inter.1 im).2
  · have empty:during lo hi=∅:=by
      apply eq_empty_iff_forall_notMem.2
      exact fun i im=>ab (((during_mem.1 im).1.trans_lt (during_mem.1 im).2).le)
    simp [empty]

theorem period_cut (F:Fin n→Nat) (W:Finset (Fin n)) {a b c:Fin (n+1)} (ab:a≤b) (bc:b≤c) :
    periodSum F W a c=periodSum F W a b+periodSum F W b c := by
  have eq:during a c∩W=(during a b∩W)∪(during b c∩W):=by
    ext i
    simp only [mem_inter,mem_union,during_mem]
    change a.val≤b.val at ab
    change b.val≤c.val at bc
    by_cases member:i∈W <;> simp [member] <;> omega
  have dis:Disjoint (during a b∩W) (during b c∩W):=disjoint_left.2 (fun _ h j=>(during_mem.1 (mem_inter.1 h).1).2.not_ge (during_mem.1 (mem_inter.1 j).1).1)
  unfold periodSum
  rw [eq,sum_union dis]

theorem prefix_bill (F:Fin n→Nat) (W:Finset (Fin n)) (k:Fin n) (quiet:∀i:Fin n, k < i → F i=0) :
    (∑i∈W,F i)≤F k+periodSum F W 0 k.castSucc := by
  have bound:∑i∈W,F i=∑i∈W.filter (·≤k),F i:=by
    symm
    apply sum_subset_zero_on_sdiff (filter_subset ..)
    · intro i im
      exact quiet i (lt_of_not_ge (fun le=>(mem_sdiff.1 im).2 (mem_filter.2 ⟨(mem_sdiff.1 im).1,le⟩)))
    · exact fun _ _=>rfl
  have sub:W.filter (·≤k)⊆insert k (during 0 k.castSucc∩W):=by
    intro i im
    obtain ⟨iw,ik⟩:=mem_filter.1 im
    rcases ik.eq_or_lt with same|early
    · exact same ▸ mem_insert_self ..
    · exact mem_insert_of_mem (mem_inter.2 ⟨during_mem.2 ⟨Nat.zero_le _,early⟩,iw⟩)
  have nothere:k∉during 0 k.castSucc∩W:=fun im=>(during_mem.1 (mem_inter.1 im).1).2.false
  rw [bound]
  change _≤F k+∑i∈during 0 k.castSucc∩W,F i
  rw [←sum_insert nothere]
  exact sum_le_sum_of_subset sub

#print axioms clipped_period
end
end SplayLaminar.Preorder.Execution
