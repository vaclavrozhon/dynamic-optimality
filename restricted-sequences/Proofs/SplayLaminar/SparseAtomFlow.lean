import SplayLaminar.SparseAtomLife

/-! Unqueried leaves retire at their unique owner.  An own row with a
nonempty right daughter removes exactly the live prefix ending at its pivot.
The mirrored statement and the constant foreign orientation are on the
original directed time history. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayOrdinary BinaryTree SplayTree Finset Classical
noncomputable section
variable (E : PartialExecution)

theorem alive_zero {c y : Nat} (pos : 0<E.dates) : E.Alive c 0 y ↔ E.atom y=c :=
  ⟨And.left,fun col=>⟨col,E.owner pos y,Nat.zero_le _,E.owner_spec pos y⟩⟩

theorem alive_before {c t u y : Nat} (tu : t≤u) (live : E.Alive c u y) : E.Alive c t y :=
  let ⟨col,v,h,own⟩:=live
  ⟨col,v,tu.trans h,own⟩

theorem alive_succ {c y : Nat} (i : Fin E.dates) :
    E.Alive c (i.val+1) y ↔ E.Alive c i.val y ∧ ¬E.Own i y := by
  constructor
  · intro live
    have before := E.alive_before (Nat.le_succ _) live
    obtain ⟨_,v,iv,present⟩:=live
    exact ⟨before,fun done=>(Fin.ne_of_lt (show i<v from iv)) (E.own_unique done present)⟩
  · rintro ⟨⟨col,v,clock,own⟩,no⟩
    exact ⟨col,v,Nat.lt_of_le_of_ne clock (fun eq=>no (Fin.ext eq ▸ own)),own⟩

theorem other_unchanged {c y : Nat} {i : Fin E.dates} (other : E.atom (E.word i)≠c) :
    E.Alive c (i.val+1) y ↔ E.Alive c i.val y := by
  rw [E.alive_succ]
  exact ⟨And.left,fun v=>⟨v,fun o=>other ((E.owner_atom o).symm.trans v.1)⟩⟩

theorem after_min {s : Fin E.dates} {y : Nat} (right : ∃z,z∈(E.skeleton.row s.val).right)
    (empty : ∀z,z∉(E.skeleton.row s.val).left) :
    E.Alive (E.atom (E.word s)) (s.val+1) y ↔ E.Alive (E.atom (E.word s)) s.val y ∧ E.word s<y := by
  rw [E.alive_succ]
  apply and_congr_right
  intro a
  have cell:=(E.live_at_own a.1).1 a
  obtain ⟨z,zm⟩:=right
  have key : z∈(E.skeleton.row s.val).tree:=mem_node_iff.2 (.inr (.inr zm))
  have high : E.word s<z:=((E.skeleton.source_side s.isLt key).2).2 zm
  refine ⟨fun no=>lt_of_not_ge (fun le=>no (E.empty_daughter_owns cell ?_)),?_⟩
  · intro x xm side
    rcases side with sl|sr
    · exact empty x (((E.skeleton.source_side s.isLt xm).1).1 sl.2)
    · exact le.not_gt sr.1
  · intro gt own
    exact E.own_blocks own ((request_branch (E.skeleton.row_mem s.isLt)).key_mem key)
      (E.skeleton.subtree_in_component s key) (.inr ⟨gt,high⟩)

theorem after_max {s : Fin E.dates} {y : Nat} (left : ∃z,z∈(E.skeleton.row s.val).left)
    (empty : ∀z,z∉(E.skeleton.row s.val).right) :
    E.Alive (E.atom (E.word s)) (s.val+1) y ↔ E.Alive (E.atom (E.word s)) s.val y ∧ y<E.word s := by
  rw [E.alive_succ]
  apply and_congr_right
  intro a
  have cell:=(E.live_at_own a.1).1 a
  obtain ⟨z,zm⟩:=left
  have key : z∈(E.skeleton.row s.val).tree:=mem_node_iff.2 (.inr (.inl zm))
  have low : z<E.word s:=((E.skeleton.source_side s.isLt key).1).2 zm
  refine ⟨fun no=>lt_of_not_ge (fun le=>no (E.empty_daughter_owns cell ?_)),?_⟩
  · intro x xm side
    rcases side with sl|sr
    · exact le.not_gt sl.1
    · exact empty x (((E.skeleton.source_side s.isLt xm).2).1 sr.2)
  · intro lt own
    exact E.own_blocks own ((request_branch (E.skeleton.row_mem s.isLt)).key_mem key)
      (E.skeleton.subtree_in_component s key) (.inl ⟨lt,low⟩)

theorem foreign_order {s u v : Fin E.dates} {p q : Nat} (su : s<u) (sv : s<v)
    (a : E.Alive (E.atom (E.word s)) u.val p) (b : E.Alive (E.atom (E.word s)) v.val q)
    (ha : p∈E.skeleton.sparseHits E.initial u) (hb : q∈E.skeleton.sparseHits E.initial v) :
    (E.atom (E.word s)<E.atom (E.word u) → E.atom (E.word s)≤E.atom (E.word v)) ∧
    (E.atom (E.word u)<E.atom (E.word s) → E.atom (E.word v)≤E.atom (E.word s)) := by
  have sub:=E.positive_after_own sv b hb
  have sides:=E.skeleton.source_side s.isLt (sub.key_mem (request_key _))
  exact ⟨fun hi=>color_mono _ (not_lt.1 (fun lt=>(E.positive_forces_right su a ha hi).2 _ (sides.1.1 lt))),
    fun lo=>color_mono _ (not_lt.1 (fun gt=>(E.positive_forces_left su a ha lo).2 _ (sides.2.1 gt)))⟩

#print axioms after_min
#print axioms after_max
#print axioms foreign_order
end
end SplayLaminar.Preorder.PartialExecution
