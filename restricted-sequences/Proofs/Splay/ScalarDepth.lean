import Splay.ScalarBlocks

/-! Block proxies have no more ancestors above a donor than the original
donor. An active proxy of level l is witnessed by the l-th eligible block
member, and distinct slots get distinct witnesses. -/
namespace DequeSplay.ScalarMatching
open Finset
noncomputable section
namespace Partition
variable {n : ℕ} (D : Partition n) {A : Field n}

private def memberAt (s : Finset (Fin n)) (r : ℕ) (h : r<s.card) : Fin n :=
  s.orderEmbOfFin rfl ⟨r,h⟩

private theorem memberAt_mem (s : Finset (Fin n)) (r : ℕ) (h : r<s.card) :
    memberAt s r h∈s := Finset.orderEmbOfFin_mem .. 

private theorem memberAt_index {s : Finset (Fin n)} {r a} {v : r<s.card} {w : a<s.card}
    (eq : memberAt s r v=memberAt s a w) : r=a := by
  have same := (s.orderEmbOfFin rfl).injective eq
  exact congrArg Fin.val same

def represented {t u} (j : Fin D.total) (h : (D.field A).seen t j u) : Fin n :=
  memberAt (D.state A t (D.block j) u) (D.level j-1) (by
    change D.level j≤_ at h; have := D.level_pos j; omega)

theorem represented_ok {t u} {j : Fin D.total} (h : (D.field A).seen t j u) :
    D.group (D.represented j h)=D.block j ∧ A.seen t (D.represented j h) u :=
  D.mem_state.mp (memberAt_mem ..)

theorem represented_inj {t u} {i j : Fin D.total} (hi : (D.field A).seen t i u)
    (hj : (D.field A).seen t j u) (eq : D.represented i hi=D.represented j hj) : i=j := by
  have groups : D.block i=D.block j := by
    rw [←(D.represented_ok hi).1,eq,(D.represented_ok hj).1]
  apply D.proxy_ext groups
  unfold represented at eq
  simp only [groups] at eq
  have ranks := memberAt_index eq
  have := D.level_pos i; have := D.level_pos j
  omega

theorem last_depth (p : Fin n) (t : ℕ) (pSeen : A.seen t p (A.coord p)) :
    (D.field A).depth t (D.last p)≤A.depth t p := by
  classical
  let old := (D.field A).cone t (D.last p)
  let witnesses (j : Fin D.total) (h : j∈old) : Fin n :=
    if j=D.last p then p else D.represented j (Field.mem_cone.mp h).2
  apply Finset.card_le_card_of_injOn (f:=fun j : Fin D.total=>if h : j∈old then witnesses j h else p)
  · intro j hj
    change j∈old at hj
    change (if h : j∈old then witnesses j h else p) ∈ A.cone t p
    simp only [dite_eq_left hj,Field.mem_cone]
    by_cases last : j=D.last p
    · subst j
      simp [witnesses,pSeen]
    · have order : D.group p<D.block j := D.after_last (lt_of_le_of_ne (Field.mem_cone.mp hj).1 (Ne.symm last))
      have rep := D.represented_ok (Field.mem_cone.mp hj).2
      rw [←rep.1] at order
      simp only [witnesses,if_neg last]
      exact ⟨(D.group_lt_key order).le,A.upper _ _ (D.last_coord p) rep.2⟩
  · intro i mi j mj eq
    change i∈old at mi
    change j∈old at mj
    change (if h:i∈old then witnesses i h else p)=(if h:j∈old then witnesses j h else p) at eq
    simp only [dite_eq_left mi,dite_eq_left mj] at eq
    by_cases li : i=D.last p <;> by_cases lj : j=D.last p
    · exact li.trans lj.symm
    · have k := D.after_last (lt_of_le_of_ne (Field.mem_cone.mp mj).1 (Ne.symm lj))
      have rep := D.represented_ok (Field.mem_cone.mp mj).2
      simp [witnesses,li,lj] at eq
      rw [←rep.1,←eq] at k
      exact (lt_irrefl _ k).elim
    · have k := D.after_last (lt_of_le_of_ne (Field.mem_cone.mp mi).1 (Ne.symm li))
      have rep := D.represented_ok (Field.mem_cone.mp mi).2
      simp [witnesses,li,lj] at eq
      rw [←rep.1,eq] at k
      exact (lt_irrefl _ k).elim
    · simp [witnesses,li,lj] at eq
      exact D.represented_inj _ _ eq

end Partition
end
end DequeSplay.ScalarMatching

