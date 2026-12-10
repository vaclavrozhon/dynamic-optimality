import SplaySplit.PerturbedSweep
import SplayLaminar.PacketFloorTag

namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.StaticPath
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet
noncomputable section

theorem tag_above (t : DequeSplay.Tree) (ord:t.Ordered) (l : Nat) (lower:∀v∈t.inorder,l≤v)
    (f:Nat→Nat) {y} (ym:y∈t.inorder) : (current f y t).drop l=current f y t := by
  unfold current
  cases h:smaller y none t with
  | none=>rfl
  | some a=>
    have edge:=stored ord none ym
    rw [h] at edge
    obtain no|⟨v,vm,eq⟩:=(holder_origin _ _ _ _ edge).2
    · cases no
    · obtain rfl:=Option.some.inj eq
      have lo:=lower _ vm
      by_cases same:f a=f y <;> simp [tag,Tag.drop,same,not_lt_of_ge lo]

def cross (f : Nat→Nat) (m : NearMatch) (y : Nat) :=
  ∃ a b,(a,b)∈nearPairs m ∧ f a≠f b ∧ (y=a ∨ y=b)

def SweepRow.Cross {hi l l' t u} (f : Nat→Nat) (y:Nat) : SweepRow hi l l' t u → Prop
  | .own _ _ _ m .. => cross f m y
  | _=>False

def SweepRow.SingleColor {hi l l' t u} (f : Nat→Nat) (r : SweepRow hi l l' t u) : Prop :=
  ∀x,r.source=some x → ∀p∈t.inorder,∀y∈t.inorder,p≤x → x<y → f p≠f y

theorem near_timing (m : NearMatch) (ord:m.before.Ordered) (f : Nat→Nat) {y}
    (ym:y∈m.after.inorder) (separate:f m.sourceName≠f y) (uncrossed : ¬cross f m y) :
    current f y m.after=.internal ∨
    current f y m.after=(current f y m.before).drop (m.sourceName+1) := by
  have inventory:=m.inorder
  have old:y∈m.before.inorder:=inventory ▸ List.mem_cons_of_mem _ ym
  have order:=ord
  change m.before.inorder.Pairwise (·<·) at order
  rw [inventory] at order
  have step:=near_owner_cases m ord none ym (stored ord none old)
      (stored (List.pairwise_cons.mp order).2 none ym)
  rcases step with same|⟨released,free⟩|⟨wasFree,cap⟩
  · have endtag:=tag_above m.after (List.pairwise_cons.mp order).2 (m.sourceName+1)
      (fun z zm=>(List.pairwise_cons.mp order).1 z zm) f ym
    have eq:current f y m.after=current f y m.before:=congrArg (tag f y) same.symm
    exact .inr (eq ▸ endtag.symm)
  · right
    simp [current,free,released,tag,Tag.drop,separate]
  · cases out:smaller y none m.after with
    | none=>
      right
      simp [current,out,wasFree,tag,Tag.drop]
    | some p=>
      rw [out] at cap
      have same:f p=f y:=by
        by_contra different
        exact uncrossed ⟨p,y,(pair_edges m p y).2 cap,different,.inr rfl⟩
      left
      simp [current,out,tag,same]

theorem SweepRow.timing {hi l l' t u} (r:SweepRow hi l l' t u) (ord:t.Ordered)
    (bound:∀v∈t.inorder,l≤v) (f:Nat→Nat) {y} (ym:y∈u.inorder)
    (noReset:y∉r.resetsAt f) (uncrossed:¬r.Cross f y) (separated:r.SingleColor f) :
    current f y u=.internal ∨ current f y u=(current f y t).drop l' := by
  cases r with
  | idle=>right;exact (tag_above _ ord l bound f ym).symm
  | far m=>
    have endord:=ord
    change m.before.inorder.Pairwise (·<·) at endord
    rw [←m.after_keys] at endord
    have before:y∈m.before.inorder:=m.after_keys ▸ ym
    have frozen:=no_reset_tag f m ord none (stored ord none before) (stored endord none ym) (by simpa [SweepRow.resetsAt] using noReset)
    exact .inr (frozen.symm.trans (tag_above _ ord l bound f before).symm)
  | own x T m bst has lx hx src start tape=>
    have beforeOrd:=clip_order x hi T bst
    rw [←start] at beforeOrd
    have order:=beforeOrd
    change m.before.inorder.Pairwise (·<·) at order
    rw [m.inorder,src] at order
    have xy:x<y:=(List.pairwise_cons.mp order).1 y ym
    have ym1:y∈m.before.inorder:=m.inorder ▸ List.mem_cons_of_mem _ ym
    rw [start,clip_filter _ bst] at ym1
    have data:=List.mem_filter.1 ym1
    have rank:=data.2
    change decide (x≤y ∧ y≤hi)=true at rank
    have yh: y≤hi := (of_decide_eq_true rank).2
    have yOld:y∈(clip l hi T).inorder:=by
      rw [clip_filter _ bst]
      exact List.mem_filter.2 ⟨data.1,decide_eq_true ⟨(lx.trans xy.le),yh⟩⟩
    have xOld:x∈(clip l hi T).inorder:=by
      rw [clip_filter _ bst]
      exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 has,decide_eq_true ⟨lx,hx⟩⟩
    have separate:=separated x (by simp [SweepRow.source,SweepRow.ownMatch,src])
    have move:=near_timing m beforeOrd f ym (src ▸ separate _ xOld _ yOld le_rfl xy) uncrossed
    rcases move with good|free
    · exact .inl good
    · right
      rw [free,src,start,floor_tag f bst lx xy yh yOld (fun p pm px=>separate p pm y yOld px.le xy)]
      exact Tag.drop_twice _ (Nat.le_succ _)

end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.SweepRow.timing
