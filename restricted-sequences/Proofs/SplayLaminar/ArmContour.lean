import SplayLaminar.OwnMinimum
import Mathlib.Tactic

/-! Change of the exposed far contour in the proper one-sided phase of
a nonfork atom. These are identity-sensitive statements about the true
projected keys. They bound arbitrary near-row invalidations of old marks. -/
namespace SplayLaminar.Arm
open DequeSplay DequeSplay.Relaxed DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTraversal.Fringe Finset Classical
noncomputable section

theorem near_names (m : NearMatch) {x : Nat} (mem : x∈nearKeys m) : x∈m.before.inorder :=
  (spine_members _).1 _ (near_spine m ▸ mem)

theorem near_after_touched (m : NearMatch) (ord : m.before.Ordered) :
    ((rightSpine m.after).toFinset ∩ (nearKeys m).toFinset).card ≤2 := by
  cases m with
  | source x R =>
    apply (card_le_card (inter_subset_right)).trans
    simp [nearKeys]
  | single y Y m =>
    obtain ⟨_,_,small,big⟩ := node_bounds ord
    have sub : (rightSpine (NearMatch.single y Y m).after).toFinset ∩
        (nearKeys (.single y Y m)).toFinset ⊆ {y} := by
      intro z zm
      obtain ⟨atR,near⟩ := mem_inter.1 zm
      simp only [NearMatch.after,rightSpine,nearKeys,List.mem_toFinset,List.mem_cons] at atR near
      rcases near with rfl|nm; · exact mem_singleton_self _
      rcases atR with rfl|rm; · exact mem_singleton_self _
      have lt := small _ (near_names m nm)
      have gt := big _ ((spine_members Y).2 _ rm)
      omega
    exact (card_le_card sub).trans (by simp)
  | pair b B a A m =>
    obtain ⟨_,_,small,big⟩ := node_bounds ord
    have sub : (rightSpine (NearMatch.pair b B a A m).after).toFinset ∩
        (nearKeys (.pair b B a A m)).toFinset ⊆ {a,b} := by
      intro z zm
      obtain ⟨atR,near⟩ := mem_inter.1 zm
      simp only [NearMatch.after,rightSpine,nearKeys,List.mem_toFinset,List.mem_cons] at atR near
      rcases near with rfl|rfl|nm <;> try simp
      rcases atR with rfl|rfl|rm <;> try simp
      have lt := small z (show z∈(DequeSplay.Tree.node a m.before A).inorder from
        List.mem_append_left _ (near_names m nm))
      have gt := big _ ((spine_members B).2 _ rm)
      omega
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem near_far_growth (m : NearMatch) :
    ((rightSpine m.after).toFinset \ (rightSpine m.before).toFinset).card≤1 := by
  cases m with
  | source x R =>
    change ((rightSpine R).toFinset \ (x::rightSpine R).toFinset).card≤1
    have sub : (rightSpine R).toFinset⊆(x::rightSpine R).toFinset :=
      fun _ m=>List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_toFinset.1 m))
    rw [Finset.sdiff_eq_empty_iff_subset.2 sub]
    decide
  | single y Y m => simp [NearMatch.before,NearMatch.after,rightSpine]
  | pair b B a A m =>
    change ((a::b::rightSpine B).toFinset \ (b::rightSpine B).toFinset).card≤1
    have sub : (a::b::rightSpine B).toFinset \ (b::rightSpine B).toFinset ⊆ {a} := by
      intro z zm
      obtain ⟨old,no⟩ := mem_sdiff.1 zm
      rcases List.mem_cons.1 (List.mem_toFinset.1 old) with eq|was
      · exact mem_singleton.2 eq
      · exact False.elim (no (List.mem_toFinset.2 was))
    exact (card_le_card sub).trans (by simp)

theorem passive_contour (T : BinaryTree Nat) {l r u : Nat} (lu : l≤u) :
    (rightSpine (clip u r T)).Sublist (rightSpine (clip l r T)) := by
  induction T with
  | nil => exact .slnil
  | node k L R il ir =>
    by_cases kl : k<l
    · simp only [clip,kl,kl.trans_le lu,↓reduceIte];exact ir
    by_cases kr : r<k
    · by_cases ku : k<u
      · have beyond : r<u := kr.trans ku
        have void := clip_void (T:=R) beyond
        simp [clip,kl,kr,ku,void,rightSpine]
      · simpa only [clip,kl,kr,ku,↓reduceIte] using il
    by_cases ku : k<u
    · simp only [clip,kl,kr,ku,↓reduceIte,rightSpine]
      exact ir.cons _
    · simp only [clip,kl,kr,ku,↓reduceIte,rightSpine]
      exact ir.cons_cons _

theorem nonempty_far (m : Matching) (none : contacts m=[]) : m.before=m.after := by
  cases m <;> simp_all [contacts,Matching.before,Matching.after]

#print axioms near_after_touched
#print axioms near_far_growth
#print axioms passive_contour
end
end SplayLaminar.Arm
