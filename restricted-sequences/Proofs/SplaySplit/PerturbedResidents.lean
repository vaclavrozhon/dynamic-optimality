import SplaySplit.PerturbedSelected
import SplaySplit.PerturbedSweepFirstRelease

namespace SplaySplit.Perturbed.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.StaticPath DequeSplay.RightCompiler
open SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.Packet SplayLaminar.Packet.Retirement
noncomputable section

theorem edge_root {y:Nat} (t:DequeSplay.Tree) (hit:y∈leftSpine t) : (y,none)∈holders none t := by
  induction t with
  | nil=>simp [leftSpine] at hit
  | node k l r il ir=>
    rcases List.mem_cons.1 hit with rfl|sub <;> simp_all [holders]

theorem captured_after (m:NearMatch) (p:Option Nat) {a b} (link:(b,some a)∈captured m) :
    (b,some a)∈holders p m.after := by
  induction m with
  | source=>simp [captured] at link
  | single z Z m ih=>simp [NearMatch.after,holders,ih link]
  | pair z Z w W m ih=>
    rcases Multiset.mem_add.1 link with old|tail
    · obtain ⟨rfl,rfl⟩:=(by simpa using old : b=z ∧ a=w)
      simp [NearMatch.after,holders]
    · simp [NearMatch.after,holders,ih tail]

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

def Loses (y:Nat):SweepRow hi l l' t u→Prop
 | .own _ _ _ m ..=>∃a,(a,y)∈nearPairs m
 | _=>False

theorem loss_active (r:SweepRow hi l l' t u) (ord:t.Ordered) {y:Nat} (loses:r.Loses y) :
    y∈r.roots := by
  cases r with
  | idle | far=>exact loses.elim
  | own x T m bst has lx hx src shape tape=>
    have good:=clip_order x hi T bst
    rw [←shape] at good
    obtain ⟨a,link⟩:=loses
    exact (pair_adjacent m good link).2.1

theorem buried_of_loss (r:SweepRow hi l l' t u) (ord:t.Ordered) (f:Nat→Nat) {y:Nat}
    (loses:r.Loses y) (no:¬r.Cross f y) : current f y u=.internal := by
  cases r with
  | idle | far=>exact loses.elim
  | own x T m bst has lx hx src shape tape=>
    obtain ⟨a,link⟩:=loses
    have colors:f a=f y:=by by_contra diff;exact no ⟨a,y,link,diff,.inr rfl⟩
    have actual:=captured_after m none ((pair_edges m _ _).1 link)
    have good:=(SweepRow.own l x T m bst has lx hx src shape tape).ordered ord
    have owner:=holder_value good actual
    simp [current,←owner,tag,colors]

theorem active_data (r:SweepRow hi l l' t u) (ord:t.Ordered) (f:Nat→Nat) {y:Nat}
    (active:y∈r.roots) (notSrc:r.source≠some y) :
    y∈u.inorder ∧ current f y r.atMatch=.free := by
  cases r with
  | idle | far=>simp [roots] at active
  | own x T m bst has lx hx src shape tape=>
    have ord_:=clip_order x hi T bst
    rw [←shape] at ord_
    have ends_:y∈ends m:=active
    have live:=near_inorder ends_
    rw [m.inorder] at live
    have other:y≠m.sourceName:=by
      intro eq
      exact notSrc (by simp [source,ownMatch,eq])
    have key:=edge_root _ (near_spine m ▸ List.mem_toFinset.1 ends_)
    have holder:=holder_value ord_ key
    exact ⟨(List.mem_cons.1 live).resolve_left other,by simp [current,atMatch,←holder,tag]⟩

theorem active_own (r:SweepRow hi l l' t u) {y} (hit:y∈r.roots) : r.source=some r.atFloor := by
  cases r <;> first | exact rfl | simp [roots] at hit

theorem active_of_active (r:SweepRow hi l l' t u) (ord:t.Ordered) (f:Nat→Nat) {x z}
    (own:x∈r.roots) (live:z∈u.inorder) (hot:current f z r.atMatch=.free): z∈r.roots := by
  cases r with
  | idle | far=>simp [roots] at own
  | own x T m bst has lx hx src shape tape=>
    have old:z∈m.before.inorder:=m.inorder ▸ List.mem_cons_of_mem _ live
    have good:=clip_order x hi T bst
    rw [←shape] at good
    have key:=stored good none old
    cases val_:smaller z none m.before with
    | none=>rw [val_] at key;exact free_in_ends m key
    | some a=>by_cases eq:f a=f z <;> simp [current,atMatch,val_,tag,eq] at hot

end SweepRow

namespace Sweep
variable {n hi:Nat} (H:Sweep n hi)

theorem unselected_reset {f:Nat→Nat} {y} (outside:y∉H.selected f) (i:Fin n) :
    y∉(H.step i).resetsAt f :=
  fun inside=>outside (mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨i,mem_univ _,inside⟩)))

theorem unselected_source {f:Nat→Nat} {y} (outside:y∉H.selected f) (i:Fin n) :
    (H.step i).source≠some y := by
  intro src
  exact outside (mem_union_right _ (mem_biUnion.2 ⟨i,mem_univ _,by simp [src]⟩))

theorem active_live {f:Nat→Nat} {y} (outside:y∉H.selected f) {i j:Fin n} (hit:y∈(H.step j).roots)
    (ij:i≤j) : y∈(H.state i.succ).inorder := by
  have inJ:=((H.step j).active_data (H.ordered _) f hit (H.unselected_source outside _)).1
  have ini:=(H.inventory _ _).1 inJ
  exact (H.inventory _ _).2 ⟨ini.1,(H.floor_mono (show i.succ≤j.succ from Nat.succ_le_succ ij)).trans ini.2⟩

theorem active_pre {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f)
    {y} (outside:y∉H.selected f) {s t:Fin n} (hit:y∈(H.step t).roots) (st:s≤t) :
    current f y (H.step s).atMatch=(H.starts f y).drop (H.step s).atFloor := by
  obtain ⟨live,hot⟩:=(H.step t).active_data (H.ordered _) f hit (H.unselected_source outside _)
  exact H.pre_of_hot f live hot (fun i _ cross=>outside (H.cross_selected cross))
    (H.unselected_reset outside) (one.weak H mono) st

theorem same_packet_wait {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f)
    {x y} (outX:x∉H.selected f) (outY:y∉H.selected f)
    {i j:Fin n} (ix:x∈(H.step i).roots) (jy:y∈(H.step j).roots)
    (same:origin (H.state 0) f x=origin (H.state 0) f y) (ij:i≤j) : y∈(H.step i).roots := by
  have earlier:=H.active_pre mono one outX ix le_rfl
  have later:=H.active_pre mono one outY jy ij
  have hot:=((H.step i).active_data (H.ordered _) f ix (H.unselected_source outX _)).2
  have oldX:=((H.inventory _ _).1 (H.active_live outX ix le_rfl)).1
  have oldY:=((H.inventory _ _).1 (H.active_live outY jy ij)).1
  have initial:=release_together H.init mono oldX oldY (one i _ ((H.step i).active_own ix))
    same (earlier.symm.trans hot)
  exact (H.step i).active_of_active (H.ordered _) f ix (H.active_live outY jy ij) (later.trans initial)

theorem no_later_after_loss {f:Nat→Nat} (mono:Monotone f) (one:H.Singles f)
    {y} (outside:y∉H.selected f) {i j:Fin n} (lose:(H.step i).Loses y) (ij:i<j) :
    y∉(H.step j).roots := by
  intro hot
  have now:=(H.step i).buried_of_loss (H.ordered _) f lose (fun h=>outside (H.cross_selected h))
  let v:=fun s:Fin (n+1)=>current f y (H.state s)
  have stay:∀k:Fin n,k.succ≤j.castSucc → v k.castSucc=.internal → v k.succ=.internal := by
    intro k bound bad
    rcases (H.step k).timing (H.ordered _) (H.real_floor _) f
      (H.active_live outside hot (show k≤j from Nat.le_of_lt bound)) (H.unselected_reset outside _)
      (fun h=>outside (H.cross_selected h)) (one.weak H mono _) with done|eq
    · exact done
    · change current f y (H.state k.castSucc)=.internal at bad
      rw [bad] at eq
      exact eq
  have all (s:Fin (n+1)) (low:i.succ ≤ s) (high:s≤j.castSucc) : v s=.internal := by
    induction s using Fin.induction with
    | zero=>have impossible:i.val+1≤0:=low;omega
    | succ k ih=>
      rcases low.eq_or_lt with eq|lt
      · exact eq ▸ now
      · apply stay k high
        exact ih (show i.succ≤k.castSucc from Nat.le_of_lt_succ lt)
          ((show k.castSucc ≤ k.succ from Nat.le_succ _).trans high)
  have bad:=all j.castSucc ij le_rfl
  have live:=H.active_live outside hot le_rfl
  have pre:=(H.step j).at_tag (H.ordered _) (H.real_floor _) f live (one.weak H mono _)
  have end_:=((H.step j).active_data (H.ordered _) f hot (H.unselected_source outside _)).2
  change current f y (H.state j.castSucc)=.internal at bad
  rw [bad,end_] at pre
  cases pre

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.same_packet_wait
#print axioms SplaySplit.Perturbed.Packet.Sweep.no_later_after_loss
