import SplayLaminar.PacketWordRow

/-! Extract a literal consecutive physical phase from an ordinary
Splay word. Original time indices are retained, with idle padding. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical (seq_bst seq_member)
noncomputable section
attribute [local instance] Classical.propDecidable

def phaseDate {n : Nat} (a b i : Fin (n+1)) := max a (min b i)

theorem phase_ends {n : Nat} {a b : Fin (n+1)} (ab : a≤b) (i : Fin n) :
    (i∈during a b → phaseDate a b i.castSucc=i.castSucc ∧ phaseDate a b i.succ=i.succ) ∧
    (i∉during a b → phaseDate a b i.castSucc=phaseDate a b i.succ) := by
  constructor
  · intro inside
    obtain ⟨ai,ib⟩:=during_mem.1 inside
    have l:a≤ i.castSucc:=ai
    have r:i.succ≤b:=ib
    have step:i.castSucc≤ i.succ:=Nat.le_succ _
    simp only [phaseDate,min_eq_right (step.trans r),min_eq_right r,
      max_eq_right l,max_eq_right (l.trans step),and_self]
  · intro notIn
    by_cases early:i.val<a.val
    · have l:i.succ≤a:=early
      have ll:i.castSucc≤a:=(show i.castSucc≤ i.succ from Nat.le_succ _).trans l
      simp [phaseDate,min_eq_right (ll.trans ab),min_eq_right (l.trans ab),max_eq_left ll,max_eq_left l]
    · have after:b≤ i.castSucc:=by
        by_contra! h
        exact notIn (during_mem.2 ⟨Nat.le_of_not_lt early,h⟩)
      have r:b≤ i.succ:=after.trans (Nat.le_succ _)
      simp [phaseDate,min_eq_left after,min_eq_left r]

private theorem transport_row {hi l u l' u' : Nat} {s t s' t' : Tree} {orig : BinaryTree Nat}
    {x : Nat} {p q : Prop} (hl:l=l') (hu:u=u') (hs:s=s') (ht:t=t') (hp:p=q)
    (old : ∃r:SweepRow hi l u s t,r.Original orig x p) :
    ∃r:SweepRow hi l' u' s' t',r.Original orig x q := by
  subst_vars
  exact old

theorem word_sweep {n hi : Nat} (T : BinaryTree Nat) (w : Fin n→Nat) (bst : T.IsBST)
    (has : ∀i,w i∈T) (lo : Fin (n+1)→Nat) (a b : Fin (n+1)) (ab : a≤b)
    (bounds : ∀i∈during a b,lo i.castSucc≤hi)
    (low : ∀i∈during a b,w i<lo i.castSucc→ rowHits T w i (lo i.castSucc) hi=[])
    (outside : ∀i∈during a b,(w i<lo i.castSucc∨hi<w i)→lo i.succ=lo i.castSucc)
    (inside : ∀i∈during a b,lo i.castSucc≤w i→w i≤hi→lo i.succ=w i+1) :
    ∃H:Sweep n hi,(∀i,H.cut i=lo (phaseDate a b i)) ∧
      (∀i,H.state i=clip (H.cut i) hi (splaySeq T w (phaseDate a b i))) ∧
      (∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b)) := by
  let c:=fun i=>lo (phaseDate a b i)
  let s:=fun i=>clip (c i) hi (splaySeq T w (phaseDate a b i))
  have all (i : Fin n) : ∃r:SweepRow hi (c i.castSucc) (c i.succ) (s i.castSucc) (s i.succ),
      r.Original (splaySeq T w i.castSucc) (w i) (i∈during a b) := by
    by_cases active:i∈during a b
    · obtain ⟨first,last⟩:=(phase_ends ab i).1 active
      obtain ⟨r,facts⟩:=SweepRow.from_query (splaySeq T w i.castSucc) (seq_bst bst w _)
        (seq_member (has i) w _) (bounds i active) (outside i active) (inside i active) (low i active)
      exact transport_row (show lo i.castSucc=c i.castSucc by simp [c,first])
        (show lo i.succ=c i.succ by simp [c,last])
        (show clip (lo i.castSucc) hi (splaySeq T w i.castSucc)=s i.castSucc by simp [s,c,first])
        (show clip (lo i.succ) hi (splay (splaySeq T w i.castSucc) (w i))=s i.succ by simp [s,c,last,splaySeq_succ])
        (propext ⟨fun _=>active,fun _=>True.intro⟩) ⟨r,facts⟩
    · have eq:=(phase_ends ab i).2 active
      have row:(SweepRow.idle (c i.castSucc) (s i.castSucc) : SweepRow hi _ _ _ _).Original
          (splaySeq T w i.castSucc) (w i) (i∈during a b):=by
        constructor
        · simp [SweepRow.source,SweepRow.ownMatch,active]
        · simp [SweepRow.farVisits,active]
        · simp [SweepRow.nativeMates]
        · simp [SweepRow.ownMatch]
      exact transport_row rfl (show c i.castSucc=c i.succ from congrArg lo eq) rfl
        (show s i.castSucc=s i.succ by simp [s,c,eq]) rfl ⟨_,row⟩
  choose step witness using all
  refine ⟨⟨c,s,clip_order _ _ _ (seq_bst bst w _),?_,step⟩,fun _=>rfl,fun _=>rfl,witness⟩
  intro y ym
  exact (clip_range _ _ _ _ ym).1

end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.word_sweep
