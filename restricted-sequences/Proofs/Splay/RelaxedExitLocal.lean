import Splay.RelaxedCohortRounds
import Splay.CohortExitLocal
import Splay.CohortObserve

/-! A loss from the interior of an actual tracked block is a literal durable
capture, for every disjoint spine matching, irrespective of singleton parity. -/
namespace DequeSplay.Relaxed
open Forest CohortBudget
variable {κ : Nat}

private theorem exact_install (m : SpineMatch) {x y : Nat} (w : (x,y)∈m.links) :
    ∃X Y,m.before.Has x X ∧ m.before.Has y Y ∧ m.after.Has x (X++one y Y) := by
  induction m with
  | done => simp [SpineMatch.links] at w
  | single a A m ih =>
    obtain ⟨X,Y,hx,hy,inst⟩:=ih w
    exact ⟨X,Y,by simp [SpineMatch.before,hx],by simp [SpineMatch.before,hy],
      by simp [SpineMatch.after,inst]⟩
  | pair a A b B m ih =>
    rcases List.mem_cons.mp w with eq|rest
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      exact ⟨A,B,by simp [SpineMatch.before],by simp [SpineMatch.before],by simp [SpineMatch.after]⟩
    · obtain ⟨X,Y,hx,hy,inst⟩:=ih rest
      exact ⟨X,Y,by simp [SpineMatch.before,hx],by simp [SpineMatch.before,hy],
        by simp [SpineMatch.after,inst]⟩

theorem Trace.guarded_receipt (H : Trace κ) {t p z β : Nat} (valid : t<H.n)
    (pair : H.Capture t p z) (high : z<β) (farther : β∈(H.atTime t).roots) :
    ∃e:H.Receipt,e.donor=p ∧ e.target=z ∧ e.acquire=t := by
  apply H.clean_receipt valid pair
  obtain ⟨pop,edge⟩ := H.capture_installs valid pair
  have row := H.step t valid
  rw [pop] at row
  obtain ⟨_,kids,m,pre,post,pairs,_⟩:=row.next_pop
  obtain ⟨K,Z,own,child,inst⟩:=exact_install m (pairs ▸ pair : (p,z)∈m.links)
  have beforeP : (H.atTime t).Has p K := by rw [pre]; simp [own]
  have beforeZ : (H.atTime t).Has z Z := by rw [pre]; simp [child]
  have ord := H.ordered t valid.le
  have notK : β∉K.labels := fun h=>root_not_below ord beforeP h farther
  have notZ : β∉Z.labels := fun h=>root_not_below ord beforeZ h farther
  let full := K++one z Z
  have outside : β∉full.labels := by simp [full,one,labels,Nat.ne_of_gt high,notK,notZ]
  have old : (H.atTime (t+1)).Prefix p full := by
    exact ⟨nil,by rw [post,append_nil]; exact has_append.mpr (.inr inst)⟩
  have live := (H.atTime (t+1)).edge_labels edge
  have late := H.live_before_death (by omega) live.1
  have pEnd := (H.exact_death (by omega) live.1).1
  have pz := ((H.capture_path pair).interior ord).2.2.1
  have beta := (H.step t valid).survives (root_mem farther) (by omega : t<β)
  intro i ti ip bad
  have ft := H.protected_until (by omega : t + 1 ≤ i + 1) (by omega) (by omega)
    (by omega : p<β) old beta outside
  obtain ⟨w,k,split⟩ := (H.step i (by omega)).root_after (.inr bad)
  have active : z∈(H.atTime (i+1)).roots := by rw [split]; simp [one,roots]
  exact ft.hidden (H.ordered _ (by omega)) (by simp [full,one,labels]) active

namespace Cohort
open DequeSplay.Cohort (Least Greatest)

def Internal (H : Trace κ) (t : Nat) (xs : List Nat) (y : Nat) : Prop :=
  ∃x, (x,y)∈adj xs ∧ ∃e:H.Receipt,e.donor=x ∧ e.target=y ∧ e.acquire=t

private theorem first_or_previous {xs : List Nat} {y : Nat} (ord : xs.Pairwise (·<·)) (m : y∈xs) :
    Least xs y ∨ ∃x,(x,y)∈adj xs := by
  induction xs using adj.induct with
  | case1 => simp at m
  | case2 a => simp only [List.mem_singleton] at m; subst y; exact .inl ⟨by simp,by simp⟩
  | case3 a b tail ih =>
    rcases List.mem_cons.mp m with rfl|later
    · exact .inl ⟨List.mem_cons_self,fun z h=>by rcases List.mem_cons.mp h with rfl|h; omega; exact ((List.pairwise_cons.mp ord).1 z h).le⟩
    · rcases ih (List.pairwise_cons.mp ord).2 later with low|⟨x,hx⟩
      · have yb := low.2 b List.mem_cons_self
        have byle : b≤y := by rcases List.mem_cons.mp later with rfl|h; omega; exact ((List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 y h).le
        have eq : b=y := by omega
        exact .inr ⟨a,by simp [adj,eq]⟩
      · exact .inr ⟨x,List.mem_cons_of_mem _ hx⟩

theorem Follow.loss_cases {H : Trace κ} {s : Nat} {seed : List Nat} (F : Follow H s seed)
    {t y} (start : s≤t) (valid : t<H.n) (held : y∈F.members t) (gone : y∉F.members (t+1)) :
    H.op t=.shift y ∨ Active H t (F.members t) ∧
      (Least (F.members t) y ∨ Greatest (F.members t) y ∨ Internal H t (F.members t) y) := by
  have move:=F.next t start valid
  have sorted:=(F.placed t start valid.le).sorted (H.ordered t valid.le)
  generalize a : F.members t=xs at move held sorted ⊢
  generalize b : F.members (t+1)=ys at move gone
  cases move with
  | quiet => exact False.elim (gone held)
  | steal xs z eq =>
    have := List.mem_append.mp held
    obtain rfl : y=z := List.mem_singleton.mp (this.resolve_left gone)
    exact .inl eq
  | round pre xs post ys pop path sub bal active erased =>
    have awake : Active H t xs := ⟨pop,y,held,by rw [path]; simp [held]⟩
    refine .inr ⟨awake,?_⟩
    rcases first_or_previous sorted held with first|⟨x,adjacent⟩
    · exact .inl first
    by_cases far : ∀z∈xs,z≤y
    · exact .inr (.inl ⟨held,far⟩)
    push Not at far
    obtain ⟨β,bx,high⟩:=far
    obtain ⟨inside,tail,equal⟩:=DequeSplay.Cohort.list_adj_parts adjacent
    have xy : (H.atTime t).Consecutive x y := by
      apply DequeSplay.Cohort.consecutive_of_spine (pre:=pre++inside) (post:=tail++post)
      simp [path,equal,List.append_assoc]
    have ord:=H.ordered t valid.le
    have ⟨xr,_,lt,_⟩:=xy.interior ord
    have xt:=H.live_before_death valid.le (root_mem xr)
    rcases erased _ held gone with dying|⟨p,loss⟩
    · omega
    have py:=H.capture_path loss
    have ⟨pr,_,pylt,_⟩:=py.interior ord
    have eq : p=x := by
      rcases lt_trichotomy p x with px|h|xp
      · exact (H.consecutive_seals py le_rfl valid.le (H.live_before_death valid.le (root_mem pr)) px lt xr).elim
      · exact h
      · exact (H.consecutive_seals xy le_rfl valid.le xt xp pylt pr).elim
    subst p
    exact .inr (.inr ⟨x,adjacent,H.guarded_receipt valid loss high (by rw [path]; simp [bx])⟩)

end Cohort
end DequeSplay.Relaxed
