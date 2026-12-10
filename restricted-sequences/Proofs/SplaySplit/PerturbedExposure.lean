import SplaySplit.PerturbedDeadline
import SplayLaminar.PacketClockMoments

namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.StaticPath
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet
noncomputable section

theorem owner_mem {t:DequeSplay.Tree} (ord:t.Ordered) {z a:Nat} (zm:z∈t.inorder)
    (own:smaller z none t=some a) : a∈t.inorder := by
  have h:=stored ord none zm
  rw [own] at h
  obtain bad|⟨w,wm,ww⟩:=(holder_origin _ _ _ _ h).2
  · cases bad
  · exact Option.some.inj ww ▸ wm

/-- Equal initial external packet IDs have simultaneous release at a
source separating all original physical keys of its color. -/
theorem release_together {t:DequeSplay.Tree} (ord:t.Ordered) {f:Nat→Nat} (mono:Monotone f)
    {x z cut : Nat} (xm:x∈t.inorder) (zm:z∈t.inorder)
    (sep:∀a∈t.inorder,f a=f cut→a=cut) (same:origin t f x=origin t f z)
    (released:(current f x t).drop cut=.free) :
    (current f z t).drop cut=.free := by
  have left:=congrArg Prod.fst same
  have right:=congrArg Prod.snd same
  change f x+1=f z+1 at right
  have target:f x=f z:=by omega
  change boundCode ((smaller x none t).map f)=boundCode ((smaller z none t).map f) at left
  cases aeq:smaller x none t with
  | none=>
    cases beq:smaller z none t with
    | none=>simp [current,beq,tag,Tag.drop]
    | some b=>simp [aeq,beq,boundCode] at left
  | some a=>
    cases beq:smaller z none t with
    | none=>simp [aeq,beq,boundCode] at left
    | some b=>
      have colors:f a=f b:=by simpa [aeq,beq,boundCode] using left
      by_cases eq:f a=f x
      · simp [current,aeq,tag,eq,Tag.drop] at released
      have ac:a<cut:=by simpa [current,aeq,tag,eq,Tag.drop] using released
      have bc:b<cut:=by
        by_contra! cb
        have aa:=mono ac.le
        have bb:=mono cb
        have bad:=sep a (owner_mem ord xm aeq) (by omega)
        omega
      have nz:f b≠f z:=fun h=>eq (colors.trans (h.trans target.symm))
      simp [current,beq,tag,nz,Tag.drop,bc]

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

def roots : SweepRow hi l l' t u → Finset Nat
 | .own _ _ _ m ..=>ends m
 | _=>∅

theorem cross_source (r:SweepRow hi l l' t u) (f : Nat→Nat) {y} (h:r.Cross f y) :
    r.source=some r.atFloor := by
  cases r <;> first | exact h.elim | rfl

theorem cross_neighbor (r:SweepRow hi l l' t u) (ord:t.Ordered) (f : Nat→Nat)
    {y} (h:r.Cross f y) : ∃z,Neighbors r.roots y z ∧ f y≠f z := by
  cases r with
  | idle | far=>exact h.elim
  | own x T m bst has lx hx src shape tape=>
    obtain ⟨a,b,link,colors,eq⟩:=h
    have good:=clip_order x hi T bst
    rw [←shape] at good
    obtain ⟨am,bm,ab,adj⟩:=pair_adjacent m good link
    rcases eq with rfl|rfl
    · exact ⟨b,⟨am,bm,ab,adj⟩,colors⟩
    · exact ⟨a,⟨bm,am,ab.symm,fun z zm=>by simpa only [min_comm y a,max_comm y a] using adj z zm⟩,colors.symm⟩

theorem roots_of_free (r:SweepRow hi l l' t u) (ord:t.Ordered) (f : Nat→Nat)
    {x z} (own:r.Cross f x) (zm:z∈u.inorder) (free:current f z r.atMatch=.free) :
    z∈r.roots := by
  cases r with
  | idle | far=>exact own.elim
  | own a T m bst has la ah src shape tape=>
    have old:z∈m.before.inorder:=by rw [m.inorder]; exact List.mem_cons_of_mem _ zm
    have good:=clip_order a hi T bst
    rw [←shape] at good
    have key:=stored good none old
    cases name:smaller z none m.before with
    | none=>rw [name] at key;exact free_in_ends m key
    | some b=>
      by_cases eq:f b=f z <;> simp [current,atMatch,name,tag,eq] at free

end SweepRow

namespace Sweep
variable {n hi : Nat} (H:Sweep n hi)

/-- A first true cross-color match in a generation uninterrupted by any real FAR reset. -/
structure First (f:Nat→Nat) (y:Nat) (t:Fin n) : Prop where
  hit : (H.step t).Cross f y
  fresh : ∀i<t,¬(H.step i).Cross f y
  quiet : ∀i,y∉(H.step i).resetsAt f

def Singles (f:Nat→Nat) : Prop :=
  ∀i x,(H.step i).source=some x→∀p∈(H.state 0).inorder,f p=f x→p=x

theorem Singles.weak {f:Nat→Nat} (s:H.Singles f) (mono:Monotone f) (i:Fin n) :
    (H.step i).SingleColor f := by
  intro x row p pm y ym px xy eq
  have low:=mono px
  have high:=mono xy.le
  have bad:=s i x row y ((H.inventory _ _).1 ym).1 (by omega)
  omega

theorem First.live {f:Nat→Nat} {y : Nat} {t s:Fin n} (first:H.First f y t) (st:s≤t) :
    y∈(H.state s.succ).inorder := by
  have end_:=((H.step t).cross_survives_free (H.ordered _) f first.hit).1
  have ini:=(H.inventory _ _).1 end_
  exact (H.inventory _ _).2 ⟨ini.1,(H.floor_mono (show s.succ≤t.succ from Nat.succ_le_succ st)).trans ini.2⟩

theorem First.together {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f) {x z:Nat}
    {s t:Fin n} (a:H.First f x s) (b:H.First f z t)
    (same:origin (H.state 0) f x=origin (H.state 0) f z) (st:s≤t) :
    z∈(H.step s).roots := by
  have first:=H.first_pre f a.hit a.fresh a.quiet (one.weak H mono) le_rfl
  have second:=H.first_pre f b.hit b.fresh b.quiet (one.weak H mono) st
  have xf:=((H.step s).cross_survives_free (H.ordered _) f a.hit).2
  have xm:=(H.inventory _ _).1 (a.live H le_rfl)
  have zm:=(H.inventory _ _).1 (b.live H st)
  have sep:=one s _ ((H.step s).cross_source f a.hit)
  have release:=release_together H.init mono xm.1 zm.1 sep same (first.symm.trans xf)
  exact (H.step s).roots_of_free (H.ordered _) f a.hit (b.live H st) (second.trans release)

theorem first_squares {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f)
    (Y:Finset Nat) (date:Nat→Fin n) (first:∀y∈Y,H.First f y (date y)) :
    (∑p∈Y.image (origin (H.state 0) f),
      (Y.filter (fun y=>origin (H.state 0) f y=p)).card^2) ≤
      4*∑i:Fin n,(H.step i).roots.card := by
  classical
  apply ordered_exposure_squares Y _ date (fun i=>(H.step i).roots) univ (by simp)
  · intro x xm y ym same ord
    exact (first _ xm).together H mono one (first _ ym) same ord
  · intro p _ i _
    let E:=Y.filter (fun y=>origin (H.state 0) f y=p ∧ date y=i)
    have entries (y) (ym:y∈E) : y∈Y ∧ origin (H.state 0) f y=p ∧ date y=i := mem_filter.1 ym
    have nbr (y) (ym:y∈E) : ∃z,Neighbors (H.step i).roots y z ∧ f y≠f z := by
      obtain ⟨member,_,tm⟩:=entries y ym
      exact (H.step i).cross_neighbor (H.ordered _) f (tm ▸ (first y member).hit)
    have both:=crossing_at_an_end (H.step i).roots E f mono
      (fun y ym=>by obtain ⟨_,h,_⟩:=nbr y ym;exact h.1)
      (fun a am b bm=>by
        have eq:=congrArg Prod.snd ((entries a am).2.1.trans (entries b bm).2.1.symm)
        change f a+1=f b+1 at eq
        omega)
    have whole:E.filter (fun y=>∃z,Neighbors (H.step i).roots y z ∧ f y≠f z)=E:=filter_eq_self.2 nbr
    rwa [whole] at both

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.first_squares
