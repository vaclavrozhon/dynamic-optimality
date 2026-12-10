import SplayLaminar.MixedCenterWalls

/-! Both physically matched arms follow the old request walls of a single
pending center. Every gap hit is fresh and on the center's ancestor rows. -/
namespace SplayLaminar.Mixed.Center
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Fringe SplayTraversal.Physical
open SplayLaminar.Packet DequeSplay.StaticPath Finset
noncomputable section

variable {n M : Nat} {T : BinaryTree Nat} {w : Fin n → Nat}

def FreshHits (T : BinaryTree Nat) (w : Fin n → Nat) : Prop :=
  ∀ i y, y∈visited (splaySeq T w i.castSucc) (w i) →
    (∀j < i, w j≠y) → InComponent w i y

theorem hit_parts {i : Fin n} {l r y : Nat} :
    y∈rowHits T w i l r ↔ y∈visited (splaySeq T w i.castSucc) (w i) ∧ l≤y ∧ y≤r := by
  simp [rowHits,hitsIn,inRange]

theorem pending_of (inj:Function.Injective w) {t i : Fin n} (it:i<t) :
    ∀j < i,w j≠w t := fun j ji h=>Fin.ne_of_lt (lt_trans ji it) (inj h)

theorem bounds_word (has:∀i,w i∈T) (cap:∀y∈T,y≤M) : ∀i,w i≤M :=
  fun i=>cap _ (has i)

theorem full_active (H:FreshHits T w) (has:∀i,w i∈T) (cap:∀y∈T,y≤M)
    (inj:Function.Injective w) {t i : Fin n} (it:i<t) {y:Nat}
    (hit:y∈rowHits T w i (lo w (w t) i.castSucc) (hi w M (w t) i.castSucc)) :
    InComponent w i y ∧ InComponent w i (w t) := by
  have yr:=(hit_parts.mp hit)
  have base:y∈T := mem_iff_mem_toKeyList.mpr ((seq_keys T w i.castSucc) ▸ mem_iff_mem_toKeyList.mp (visited_mem yr.1))
  have ym:=cap y base
  have wb:=bounds_word has cap
  have pend:=pending_of inj it
  have h:=H i y yr.1 (unqueried w wb (wb t) ym pend yr.2.1 yr.2.2)
  exact ⟨h,(inside_iff w wb (wb t) inj pend).mp
    ((same_gap w wb (wb t) ym inj pend h).mpr yr.2)⟩

theorem clip_left {i : Fin n} {l c r : Nat} (cr:c≤r) {y:Nat} (m:y∈rowHits T w i l c) :
    y∈rowHits T w i l r := by
  obtain ⟨hit,ly,yc⟩:=hit_parts.mp m
  exact hit_parts.mpr ⟨hit,ly,le_trans yc cr⟩

theorem clip_right {i : Fin n} {l c r : Nat} (lc:l≤c) {y:Nat} (m:y∈rowHits T w i c r) :
    y∈rowHits T w i l r := by
  obtain ⟨hit,cy,yr⟩:=hit_parts.mp m
  exact hit_parts.mpr ⟨hit,le_trans lc cy,yr⟩

theorem proper (H:FreshHits T w) (bst:T.IsBST) (has:∀i,w i∈T) (cap:∀y∈T,y≤M)
    (inj:Function.Injective w) (t:Fin n) (a:Fin (n+1)) (at_:a≤t.castSucc) :
    Proper T w (lo w (w t)) (w t) a t.castSucc := by
  have wb:=bounds_word has cap
  have cr:=hi_center w wb (wb t)
  refine ⟨bst,has,inj,at_,fun i _=>lo_center _ _ _,?_,?_,?_,?_⟩
  · intro i im below
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y seen
    have it:i<t:=(during_mem.mp im).2
    have ac:=(full_active H has cap inj it (clip_left (cr _) seen)).2
    exact (Nat.not_le_of_gt below) ((inside_iff w wb (wb t) inj (pending_of inj it)).mpr ac).1
  · intro i im out
    rw [lo_next]
    split
    · rename_i h;rcases out with low|high
      · omega
      · omega
    · rfl
  · intro i im low high
    have it:i<t:=(during_mem.mp im).2
    have ne:w i≠w t:=fun h=>Fin.ne_of_lt it (inj h)
    rw [lo_next,if_pos (lt_of_le_of_ne high ne)]
    omega
  · intro i im _ y seen
    exact (full_active H has cap inj (during_mem.mp im).2 (clip_left (cr _) seen)).1

theorem lo_active (H:FreshHits T w) (has:∀i,w i∈T) (cap:∀y∈T,y≤M)
    (inj:Function.Injective w) {t i:Fin n} (it:i<t) {y:Nat}
    (m:y∈rowHits T w i (lo w (w t) i.castSucc) (w t)) : InComponent w i y :=
  (full_active H has cap inj it (clip_left (hi_center w (bounds_word has cap) (bounds_word has cap t) _) m)).1

theorem hi_active (H:FreshHits T w) (has:∀i,w i∈T) (cap:∀y∈T,y≤M)
    (inj:Function.Injective w) {t i:Fin n} (it:i<t) {y:Nat}
    (m:y∈rowHits T w i (w t) (hi w M (w t) i.castSucc)) : InComponent w i y :=
  (full_active H has cap inj it (clip_right (lo_center w _ _) m)).1

theorem hi_quiet (H:FreshHits T w) (has:∀i,w i∈T) (cap:∀y∈T,y≤M)
    (inj:Function.Injective w) {t i:Fin n} (it:i<t)
    (above:hi w M (w t) i.castSucc<w i) : rowHits T w i (w t) (hi w M (w t) i.castSucc)=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y seen
  have ac:=(full_active H has cap inj it (clip_right (lo_center w _ _) seen)).2
  have wb:=bounds_word has cap
  exact (Nat.not_le_of_gt above) ((inside_iff w wb (wb t) inj (pending_of inj it)).mpr ac).2

theorem hi_stable (has:∀i,w i∈T) (cap:∀y∈T,y≤M)
    (t i:Fin n) (out:w i<w t ∨ hi w M (w t) i.castSucc<w i) :
    hi w M (w t) i.succ=hi w M (w t) i.castSucc := by
  have wb:=bounds_word has cap
  rw [hi_next w wb (wb t)]
  split
  · rcases out with h|h <;> omega
  · rfl

theorem hi_own (has:∀i,w i∈T) (cap:∀y∈T,y≤M) (inj:Function.Injective w)
    {t i:Fin n} (it:i<t) (above:w t≤w i) (below:w i≤hi w M (w t) i.castSucc) :
    hi w M (w t) i.succ=w i-1 ∧ 0<w i := by
  have wb:=bounds_word has cap
  have ne:w t≠w i:=fun eq=>Fin.ne_of_lt it (inj eq.symm)
  have strict:=lt_of_le_of_ne above ne
  rw [hi_next w wb (wb t),if_pos strict]
  omega
end
end SplayLaminar.Mixed.Center
