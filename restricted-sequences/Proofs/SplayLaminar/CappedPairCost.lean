import SplayLaminar.CappedMatch
import SplayLaminar.CappedHeavy

namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe DequeSplay DequeSplay.RightCompiler Finset Classical
noncomputable section

def light (f : Nat → Nat) (K : Nat) (S : Finset Nat) (c : Nat) : Bool :=
  decide ((fiber f c S).card ≤ K)

def thinList (f : Nat → Nat) (K : Nat) (S : Finset Nat) (xs : List Nat) :=
  xs.filter (light f K S ∘ f)

theorem pair_cost (f : Nat → Nat) (mono : Monotone f) (C : Finset Nat) (K : Nat)
    (m : Matching) (ord : m.before.Ordered) (cover : ∀x ∈ contacts m, f x ∈ C) :
    (thinList f K (farSet m.before) (contacts m)).length + 2*mass f C K (farSet m.after) ≤
      2*mass f C K (farSet m.before) + (thinList f K (farSet m.before) (singleKeys m)).length +
      (heavy f K (farSet m.before) (contacts m).toFinset).card := by
  let S := farSet m.before
  let thin := light f K S
  let D := ((lost m).filter (thin ∘ f)).toFinset
  have perm : (lost m ++ rightSpine m.after).Perm (rightSpine m.before) := by
    rw [contour_after, contour_before, ← List.append_assoc]
    exact (loss_partition m).append_right _
  have ordered := (spine_order m.before ord).2
  have nd := List.nodup_append.mp (perm.nodup_iff.mpr (ordered.imp Nat.ne_of_lt))
  have lostSeen (x) (xm:x∈lost m) : x∈contacts m :=
    (loss_partition m).mem_iff.mp (List.mem_append_left _ xm)
  have dMem {x} (xm:x∈D) : x∈lost m ∧ thin (f x)=true :=
    List.mem_filter.mp (List.mem_toFinset.mp xm)
  have sub : farSet m.after ⊆ S \ D := by
    intro x xm
    refine mem_sdiff.mpr ⟨far_sub m xm,?_⟩
    intro xd
    exact nd.2.2 x (dMem xd).1 x (List.mem_toFinset.mp xm) rfl
  have small := thin_drop (f:=f) (C:=C) (K:=K) sub (fun x h =>
    List.mem_toFinset.mpr (perm.mem_iff.mp (List.mem_append_left _ (dMem h).1)))
    (fun x h => cover x (lostSeen x (dMem h).1))
    (fun x h => of_decide_eq_true (dMem h).2)
  have dSize : D.card=((lost m).filter (thin ∘ f)).length :=
    List.toFinset_card_of_nodup (nd.1.filter _)
  have headOrder : (contacts m).Pairwise (fun x y => f x ≤ f y) := by
    rw [contour_before] at ordered
    exact (List.pairwise_append.mp ordered).1.imp (fun h => mono h.le)
  have bSize := List.toFinset_card_of_nodup (boundary_nodup f thin m headOrder)
  have bs : (boundary f thin m).toFinset ⊆ heavy f K S (contacts m).toFinset := by
    intro c cm
    obtain ⟨x,xm,eq,off⟩ := boundary_mem f thin m (List.mem_toFinset.mp cm)
    refine mem_filter.mpr ⟨mem_image.mpr ⟨x,List.mem_toFinset.mpr xm,eq⟩,?_⟩
    exact Nat.lt_of_not_ge (of_decide_eq_false off)
  have count := card_le_card bs
  have tally := contact_tally f thin m
  change ((contacts m).filter (thin ∘ f)).length + 2*mass f C K (farSet m.after) ≤
    2*mass f C K S + ((singleKeys m).filter (thin ∘ f)).length + (heavy f K S (contacts m).toFinset).card
  omega

theorem matching_heavy (f : Nat → Nat) (mono : Monotone f) (K : Nat)
    (m : Matching) (ord : m.before.Ordered) :
    (K+1)*(heavy f K (farSet m.before) (contacts m).toFinset).card ≤
      (contacts m).length + (K+1)*(if contacts m=[] then 0 else 1) := by
  have sorted := (spine_order m.before ord).2
  rw [contour_before] at sorted
  have head := (List.pairwise_append.mp sorted).1
  have cut := (List.pairwise_append.mp sorted).2.2
  have unique:=List.toFinset_card_of_nodup (head.imp Nat.ne_of_lt)
  have g := heavy_prefix f K (farSet m.before) (contacts m).toFinset (by
    intro a am b bm
    obtain ⟨b0,bn⟩:=mem_sdiff.mp bm
    have old := List.mem_toFinset.mp b0
    rw [contour_before] at old
    rcases List.mem_append.mp old with h|h
    · exact False.elim (bn (List.mem_toFinset.mpr h))
    · exact mono (cut a (List.mem_toFinset.mp am) b h).le)
  simpa [unique] using g

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.pair_cost
#print axioms SplayLaminar.Arm.Capped.matching_heavy
