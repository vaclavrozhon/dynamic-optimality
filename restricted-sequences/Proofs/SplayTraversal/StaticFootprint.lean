module
public import SplayTraversal.PastUpper

/-! On an arbitrary contiguous word segment of successful Splay searches,
even with repeats, the distinct names visited are exactly the union of the
static search paths in its starting tree. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {α : Type} [LinearOrder α] {m : Nat}

theorem first_exposure {t : BinaryTree α} (w : Fin m→α) (bst : t.IsBST) (has : ∀i,w i∈t)
    (s : Fin (m+1)) (i : Fin m) (si : s.val ≤ i.val) (z : α)
    (prior : ∀j : Fin m,s.val ≤ j.val → j.val < i.val → z∉visited (splaySeq t w s) (w j)) :
    z∈visited (splaySeq t w i.castSucc) (w i) ↔ z∈visited (splaySeq t w s) (w i) := by
  by_cases here : z∈splaySeq t w s
  · obtain ⟨a,b,sub⟩:=exists_original_branch here
    have before (j : Fin m) := hit_root_iff (seq_bst bst w s) (seq_member (has j) w s) sub
    exact (seq_hit_root_iff w bst has s i si sub (fun j sj ji contained=>prior j sj ji ((before j).mpr contained))).trans
      (before i).symm
  · apply iff_of_false _ (fun v=>here (visited_mem v))
    intro v
    have mem:=mem_iff_mem_toKeyList.mp (visited_mem v)
    rw [seq_keys] at mem
    exact here (seq_member (mem_iff_mem_toKeyList.mpr mem) w s)

theorem static_footprint {t : BinaryTree α} (w : Fin m→α) (bst : t.IsBST) (has : ∀i,w i∈t)
    (s e : Fin (m+1)) (z : α) :
    (∃i : Fin m,s.val ≤ i.val ∧ i.val < e.val ∧ z∈visited (splaySeq t w i.castSucc) (w i)) ↔
    (∃i : Fin m,s.val ≤ i.val ∧ i.val < e.val ∧ z∈visited (splaySeq t w s) (w i)) := by
  classical
  constructor
  · rintro ⟨i,si,ie,hit⟩
    by_contra never
    have earlier (j : Fin m) (sj : s.val ≤ j.val) (ji : j.val < i.val) :
        z∉visited (splaySeq t w s) (w j) := fun h=>never ⟨j,sj,ji.trans ie,h⟩
    exact never ⟨i,si,ie,(first_exposure w bst has s i si z earlier).mp hit⟩
  · rintro ⟨i,si,ie,hit⟩
    let candidates := Finset.univ.filter (fun j : Fin m=>s.val ≤ j.val ∧ j.val < e.val ∧
      z∈visited (splaySeq t w s) (w j))
    have members (j : Fin m) : j∈candidates ↔ s.val ≤ j.val ∧ j.val < e.val ∧
        z∈visited (splaySeq t w s) (w j) := by simp [candidates]
    have someHit : candidates.Nonempty:=⟨i,(members i).mpr ⟨si,ie,hit⟩⟩
    let d:=candidates.min' someHit
    obtain ⟨sd,de,static⟩:=(members d).mp (Finset.min'_mem _ someHit)
    refine ⟨d,sd,de,(first_exposure w bst has s d sd z ?_).mpr static⟩
    intro j sj jd seen
    have comp : d ≤ j:=Finset.min'_le _ j ((members j).mpr ⟨sj,jd.trans de,seen⟩)
    exact (Nat.not_lt_of_ge comp) jd

#print axioms static_footprint
end SplayTraversal.Physical
