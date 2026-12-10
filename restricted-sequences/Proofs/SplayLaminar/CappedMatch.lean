import SplayLaminar.CappedFar

namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe DequeSplay.RightCompiler Finset Classical
noncomputable section

def lost : Matching → List Nat
  | .done _ => []
  | .single _ _ m => lost m
  | .pair x _ _ _ m => x :: lost m

theorem loss_partition (m : Matching) : (lost m ++ winners m).Perm (contacts m) := by
  induction m with
  | done t => exact List.Perm.nil
  | single x X m ih => exact List.perm_middle.trans (ih.cons x)
  | pair x X y Y m ih => exact (List.perm_middle.trans (ih.cons y)).cons x

def boundary (f : Nat → Nat) (thin : Nat → Bool) : Matching → List Nat
  | .done _ => []
  | .single _ _ m => boundary f thin m
  | .pair x _ y _ m =>
    if !thin (f x) && thin (f y) then f x :: boundary f thin m else boundary f thin m

theorem boundary_mem (f : Nat → Nat) (thin : Nat → Bool) (m : Matching) {c : Nat}
    (seen : c ∈ boundary f thin m) : ∃x ∈ contacts m, f x=c ∧ thin c=false := by
  induction m with
  | done t => simp [boundary] at seen
  | single x X m ih =>
    obtain ⟨y,ym,fy,cc⟩ := ih seen
    exact ⟨y,List.mem_cons_of_mem _ ym,fy,cc⟩
  | pair x X y Y m ih =>
    unfold boundary at seen
    split at seen
    next yes =>
      rw [List.mem_cons] at seen
      rcases seen with rfl|hm
      · exact ⟨_,List.mem_cons_self,rfl,by cases h:thin (f x) <;> simp_all⟩
      · obtain ⟨z,zm,fz,tc⟩ := ih hm
        exact ⟨z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ zm),fz,tc⟩
    next no =>
      obtain ⟨z,zm,fz,tc⟩ := ih seen
      exact ⟨z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ zm),fz,tc⟩

theorem boundary_nodup (f : Nat → Nat) (thin : Nat → Bool) (m : Matching)
    (ord : (contacts m).Pairwise (fun a b => f a ≤ f b)) : (boundary f thin m).Nodup := by
  induction m with
  | done t => exact List.nodup_nil
  | single x X m ih => exact ih ord.tail
  | pair x X y Y m ih =>
    have tail := ih ord.tail.tail
    unfold boundary
    split
    next both =>
      apply List.nodup_cons.mpr
      refine ⟨?_,tail⟩
      intro seen
      obtain ⟨z,zm,eq,_⟩ := boundary_mem f thin m seen
      have yz := List.rel_of_pairwise_cons ord.tail zm
      have xy := List.rel_of_pairwise_cons ord (List.mem_cons_self (a:=y))
      have same : f x=f y := by omega
      simp [same] at both
    next no => exact tail

theorem contact_tally (f : Nat → Nat) (thin : Nat → Bool) (m : Matching) :
    ((contacts m).filter (thin ∘ f)).length ≤
    2*((lost m).filter (thin ∘ f)).length + ((singleKeys m).filter (thin ∘ f)).length +
    (boundary f thin m).length := by
  induction m with
  | done t => simp [contacts,lost,singleKeys,tape,boundary]
  | single x X m ih =>
    cases hx:thin (f x) <;>
      simp [contacts,lost,singleKeys,tape,boundary,Function.comp_def,hx] at ih ⊢ <;> omega
  | pair x X y Y m ih =>
    cases hx:thin (f x) <;> cases hy:thin (f y) <;>
      simp [contacts,lost,singleKeys,tape,boundary,Function.comp_def,hx,hy] at ih ⊢ <;> omega

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.boundary_nodup
#print axioms SplayLaminar.Arm.Capped.contact_tally
