import SplaySplit.PerturbedTiming

namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.StaticPath
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet
noncomputable section

/-- Until a target's first cross its survivor tag is obtained by discarding
the initial real holder at its actual retirement, unless it has become
permanently internal. A free terminal snapshot rules out the second case. -/
theorem tag_until {n : Nat} (v : Fin (n+1)→Tag) (floor : Fin (n+1)→Nat)
    (clock:Monotone floor) (T : Fin (n+1)) (survives:v T≠.internal)
    (start:(v 0).drop (floor 0)=v 0)
    (step:∀i:Fin n,i.succ≤T → v i.succ=.internal ∨ v i.succ=(v i.castSucc).drop (floor i.succ))
    {s : Fin (n+1)} (sT:s≤T) : v s=(v 0).drop (floor s) := by
  have old : Antitone (fun i=>i≤T ∧ v i≠.internal) := by
    apply Fin.antitone_iff_succ_le.2
    intro i both
    refine ⟨(show i.castSucc ≤ i.succ from Nat.le_succ _).trans both.1,?_⟩
    intro was
    rcases step i both.1 with endBad|keep
    · exact both.2 endBad
    · rw [was] at keep
      exact both.2 keep
  induction s using Fin.induction with
  | zero => exact start.symm
  | succ i ih =>
    have prev:i.castSucc ≤ i.succ:=Nat.le_succ _
    rcases step i sT with bad|retain
    · exact False.elim ((old sT ⟨le_rfl,survives⟩).2 bad)
    · rw [retain,ih (prev.trans sT),Tag.drop_twice _ (clock prev)]

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

def atMatch : SweepRow hi l l' t u → DequeSplay.Tree
  | .idle _ s=>s
  | .far _ m=>m.before
  | .own _ _ _ m ..=>m.before

def atFloor (r:SweepRow hi l l' t u) := r.source.getD l

theorem at_tag (r:SweepRow hi l l' t u) (ord:t.Ordered) (bound:∀v∈t.inorder,l≤v)
    (f : Nat→Nat) {y} (ym:y∈u.inorder) (separated:r.SingleColor f) :
    current f y r.atMatch=(current f y t).drop r.atFloor := by
  cases r with
  | idle => exact (tag_above _ ord l bound f ym).symm
  | far m => exact (tag_above _ ord l bound f (m.after_keys ▸ ym)).symm
  | own x T m bst has lx xh src shape tape =>
    have present:=((SweepRow.own l x T m bst has lx xh src shape tape).inventory bound y).1 ym
    have live:y∈(clip l hi T).inorder:=present.1
    have xy:x<y:=present.2
    have mem:=live
    rw [clip_filter _ bst] at mem
    have cond:decide (l≤y ∧ y≤hi)=true := (List.mem_filter.1 mem).2
    have yh:=(of_decide_eq_true cond).2
    have separate:=separated x (by simp [source,ownMatch,src])
    simpa [atMatch,atFloor,source,ownMatch,src,shape] using
      floor_tag f bst lx xy yh live (fun a am ax=>separate a am y live ax.le xy)

theorem before_atFloor (r:SweepRow hi l l' t u) : l≤r.atFloor := by
  cases r with
  | idle | far=>exact le_rfl
  | own x T m bst has lx xh src shape tape=>simpa [atFloor,source,ownMatch,src] using lx

theorem cross_survives_free (r:SweepRow hi l l' t u) (ord:t.Ordered) (f : Nat→Nat)
    {y} (yes:r.Cross f y) : y∈u.inorder ∧ current f y r.atMatch=.free := by
  cases r with
  | idle | far=>exact False.elim yes
  | own x T m bst has lx xh src shape tape=>
    obtain ⟨a,b,link,diff,eq⟩:=yes
    have mord:=clip_order x hi T bst
    rw [←shape] at mord
    have pair:=pair_adjacent m mord link
    have active:y∈ends m:=eq.elim (fun h=>h ▸ pair.1) (fun h=>h ▸ pair.2.1)
    have before:=near_inorder active
    have cutoff : y≠m.sourceName := by
      have nonSource : ∀ (k:NearMatch) (ok:k.before.Ordered),∀(p q:Nat),(p,q)∈nearPairs k →
          p≠k.sourceName ∧ q≠k.sourceName := by
        intro k;induction k with
        | source x r=>simp [nearPairs]
        | single a A k ih=>
          intro ok p q edge
          exact ih (node_bounds ok).1 p q edge
        | pair z Z w W k ih=>
          intro ok p q edge
          obtain ⟨inner,_,outer,_⟩:=node_bounds ok
          obtain ⟨ko,_,low,_⟩:=node_bounds inner
          rcases List.mem_cons.1 edge with same|rest
          · obtain ⟨rfl,rfl⟩:=Prod.mk.inj same
            have key:k.sourceName∈k.before.inorder:=by rw [k.inorder];simp
            have l:=low _ key
            have wz:p<q:=outer p (by simp [inorder])
            change p≠k.sourceName ∧ q≠k.sourceName
            omega
          · exact ih ko p q rest
      obtain ⟨left,right⟩:=nonSource m mord a b link
      rcases eq with rfl|rfl <;> assumption
    have output:y∈m.after.inorder:=by
      rw [m.inorder] at before
      exact (List.mem_cons.1 before).resolve_left cutoff
    have seen : (y,none)∈holders none m.before:=by
      have rootTo : ∀ (v:DequeSplay.Tree) {k},k∈SplayTraversal.Fringe.leftSpine v → (k,none)∈holders none v := by
        intro v
        induction v with
        | nil=>simp [SplayTraversal.Fringe.leftSpine]
        | node k l r il ir=>
          intro name hm
          rcases List.mem_cons.1 hm with rfl|hm
          · simp [holders]
          · simp [holders,il hm]
      exact rootTo m.before (near_spine m ▸ List.mem_toFinset.1 active)
    have holder:=holder_value mord seen
    exact ⟨output,by simp [atMatch,current,←holder,tag]⟩

end SweepRow

namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)
def starts (f:Nat→Nat) (y:Nat) := current f y (H.state 0)

theorem pre_of_hot (f:Nat→Nat) {y} {t : Fin n} (survive:y∈(H.state t.succ).inorder)
    (final:current f y (H.step t).atMatch=.free)
    (noEarlier:∀i<t,¬(H.step i).Cross f y)
    (clear:∀i : Fin n,y∉(H.step i).resetsAt f) (separate:∀i,(H.step i).SingleColor f)
    {s : Fin n} (st:s≤t) :
    current f y (H.step s).atMatch=(H.starts f y).drop (H.step s).atFloor := by
  have inv:=(H.inventory t.succ y).1 survive
  have live (i:Fin n) (it:i≤t):y∈(H.state i.succ).inorder:=
    (H.inventory i.succ y).2 ⟨inv.1,(H.floor_mono (show i.succ≤t.succ from Nat.succ_le_succ it)).trans inv.2⟩
  have finalTag:=(H.step t).at_tag (H.ordered _) (H.real_floor _) f survive (separate t)
  have finalOk:current f y (H.state t.castSucc)≠.internal := by
    intro forbidden
    rw [forbidden] at finalTag
    rw [final] at finalTag
    cases finalTag
  have fixed:=tag_until (fun j=>current f y (H.state j)) H.cut H.floor_mono t.castSucc finalOk
    (tag_above _ H.init _ H.floor_init f inv.1)
    (fun i before=>(H.step i).timing (H.ordered _) (H.real_floor _) f
      (live i (show i≤t from Nat.le_of_lt before)) (clear i) (noEarlier i before) (separate i))
    (show s.castSucc≤t.castSucc from st)
  rw [(H.step s).at_tag (H.ordered _) (H.real_floor _) f (live s st) (separate s),fixed]
  exact Tag.drop_twice _ (H.step s).before_atFloor

theorem first_pre (f:Nat→Nat) {y} {t : Fin n} (last:(H.step t).Cross f y)
    (noEarlier:∀i<t,¬(H.step i).Cross f y)
    (clear:∀i : Fin n,y∉(H.step i).resetsAt f) (separate:∀i,(H.step i).SingleColor f)
    {s : Fin n} (st:s≤t) :
    current f y (H.step s).atMatch=(H.starts f y).drop (H.step s).atFloor := by
  obtain ⟨survive,final⟩:=(H.step t).cross_survives_free (H.ordered _) f last
  exact H.pre_of_hot f survive final noEarlier clear separate st

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.first_pre
