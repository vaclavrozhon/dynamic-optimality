import Geometry.TraversalCorridor

/-! Literal changes of direction in a target column and a pair of changes
forced by an immediate excursion to the other side. Dates refer to the actual
signed-height execution, including any lowered unary thresholds. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

def Previous (t u y : Nat) : Prop :=
  A.Hit t y ∧ A.Hit u y ∧ t < u ∧ ∀v, t < v → v < u → ¬ A.Hit v y

def Changed (u y : Nat) : Prop :=
  ∃t, A.Previous t u y ∧ ((A.src t < y ∧ y < A.src u) ∨ (A.src u < y ∧ y < A.src t))

def switchSites : List (Nat × Nat) :=
  ((List.range n).flatMap (fun t=>(List.range n).map (fun y=>(t,y)))).filter
    (fun e=>decide (A.Changed e.1 e.2))

theorem previous_unique {t t' u y} (h : A.Previous t u y) (k : A.Previous t' u y) : t=t' := by
  by_cases lt : t<t'
  · exact False.elim (h.2.2.2 _ lt k.2.2.1 k.1)
  by_cases gt : t'<t
  · exact False.elim (k.2.2.2 _ gt h.2.2.1 h.1)
  omega

theorem previous_next_unique {t u v y} (h : A.Previous t u y) (k : A.Previous t v y) : u=v := by
  by_cases lt : u<v
  · exact False.elim (k.2.2.2 _ h.2.2.1 lt h.2.1)
  by_cases gt : v<u
  · exact False.elim (h.2.2.2 _ k.2.2.1 gt k.2.1)
  omega

theorem mem_switchSites (e : Nat × Nat) : e∈A.switchSites ↔ A.Changed e.1 e.2 := by
  classical
  rcases e with ⟨u,y⟩
  simp only [switchSites,List.mem_filter,decide_eq_true_eq,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · exact fun h=>h.2
  · intro h
    obtain ⟨t,pr,sg⟩:=h
    exact ⟨⟨u,A.hit_time pr.2.1,y,(A.hit_live pr.2.1).1,rfl⟩,t,pr,sg⟩

theorem switchSites_nodup : A.switchSites.Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    exact (List.nodup_range).map (fun z=>(t,z)) (fun _ _ hz eq=>hz (Prod.mk.inj eq).2)
  · apply List.Pairwise.imp _ List.nodup_range
    rintro s t ne ⟨u,y⟩ hs ⟨v,z⟩ ht same
    simp only [List.mem_map,List.mem_range,Prod.mk.injEq] at hs ht
    obtain ⟨_,_,eq,_⟩:=hs; obtain ⟨_,_,eq',_⟩:=ht
    exact ne (eq.trans ((Prod.mk.inj same).1.trans eq'.symm))

def oldDirection (p t : Nat) : Bool := decide (A.src t<p)

def Original (p t : Nat) (d : Bool) : Prop :=
  A.Hit t p ∧ A.src t≠p ∧ A.oldDirection p t=d

theorem original_side_distinct {p t u d}
    (a : A.Original p t d) (b : A.Original p u (!d)) :
    (A.src t<p ∧ p<A.src u) ∨ (A.src u<p ∧ p<A.src t) := by
  unfold Original oldDirection at *
  cases d <;> simp_all <;> omega

/-- At a donor p, the next actual contact takes the opposite side, and a
later contact comes back to the original side. The intervening contacts
may repeat the opposite side arbitrarily often. -/
structure Excursion (p t : Nat) (d : Bool) : Prop where
  start : A.Original p t d
  witnesses : ∃a b, A.Previous t a p ∧ A.Original p a (!d) ∧ a<b ∧ A.Original p b d

/-- Select the first opposite contact and the first subsequent return. -/
def Excursion.first {p t d} (h : A.Excursion p t d) := Classical.choose h.witnesses

private theorem excursion_first_info {p t d} (h : A.Excursion p t d) :
    A.Previous t (h.first) p ∧ A.Original p h.first (!d) ∧
    ∃b,h.first<b ∧ A.Original p b d := by
  obtain ⟨b,pr,opp,ab,orig⟩:=Classical.choose_spec h.witnesses
  exact ⟨pr,opp,b,ab,orig⟩


theorem leastDate {P : Nat → Prop} (present : ∃b,P b) : ∃ b,P b ∧ ∀a,a<b→¬P a := by
  classical
  obtain ⟨b,hb⟩ := present
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases smaller : ∃a,a<b ∧ P a
    · obtain ⟨a,ab,ha⟩:=smaller; exact ih a ab ha
    · exact ⟨b,hb,fun a ab ha=>smaller ⟨a,ab,ha⟩⟩

def Excursion.back {p t d} (h : A.Excursion p t d) : Nat :=
  Classical.choose (leastDate (excursion_first_info A h).2.2)

theorem excursion_info {p t d} (h : A.Excursion p t d) :
    A.Previous t h.first p ∧ A.Original p h.first (!d) ∧
    h.first<h.back ∧ A.Original p h.back d ∧
    ∀v,h.first<v→v<h.back→¬A.Original p v d := by
  obtain ⟨pr,opp,ret⟩:=excursion_first_info A h
  obtain ⟨⟨fb,org⟩,low⟩:=Classical.choose_spec (leastDate ret)
  exact ⟨pr,opp,fb,org,fun v fv vb yes=>low v vb ⟨fv,yes⟩⟩

theorem previous_after {a b p} (ab : a<b) (ha : A.Hit a p) (hb : A.Hit b p) :
    ∃v, a≤v ∧ A.Previous v b p := by
  classical
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases oth : ∃z,a<z ∧ z<b ∧ A.Hit z p
    · obtain ⟨z,az,zb,hz⟩:=oth
      obtain ⟨v,hv,small⟩:=leastDate (P:=fun j=>j≤b ∧ a<b-j ∧ b-j<b ∧ A.Hit (b-j) p)
        ⟨b-z,by omega,by simpa [Nat.sub_sub_self (by omega : z≤b)] using az,
          by simpa [Nat.sub_sub_self (by omega : z≤b)] using zb,
          by simpa [Nat.sub_sub_self (by omega : z≤b)] using hz⟩
      refine ⟨b-v,by omega,hv.2.2.2,hb,hv.2.2.1,?_⟩
      intro t lt gt ht
      have eq : b-(b-t)=t := by omega
      exact small (b-t) (by omega) ⟨by omega,by omega,by omega,by simpa [eq] using ht⟩
    · exact ⟨a,by omega,ha,hb,ab,fun v av vb h=>oth ⟨v,av,vb,h⟩⟩

theorem excursion_changes {p t d} (h : A.Excursion p t d) :
    A.Changed h.first p ∧ A.Changed h.back p := by
  obtain ⟨pr,opp,fb,org,skip⟩:=A.excursion_info h
  refine ⟨⟨t,pr,A.original_side_distinct h.start opp⟩,?_⟩
  obtain ⟨v,av,last⟩:=A.previous_after fb opp.1 org.1
  have live := A.hit_live org.1
  have unequal : A.src v≠p := live.2 _ last.2.2.1
  have vd : A.Original p v (!d) := by
    by_cases eq : v=h.first
    · simpa [eq] using opp
    · have no:=skip v (by omega) last.2.2.1
      refine ⟨last.1,unequal,?_⟩
      have ne : A.oldDirection p v≠d := fun bad=>no ⟨last.1,unequal,bad⟩
      cases d <;> cases e : A.oldDirection p v <;> simp_all
  exact ⟨v,last,by simpa using A.original_side_distinct vd (by simpa using org)⟩

theorem excursion_separated {p t v d} (h : A.Excursion p t d) (h' : A.Excursion p v d)
    (lt : t<v) : h.back≤v ∧ v<h'.first := by
  obtain ⟨pr,opp,_,_,skip⟩:=A.excursion_info h
  obtain ⟨pr',_⟩:=A.excursion_info h'
  refine ⟨?_,pr'.2.2.1⟩
  have pv : h.first≤v := by
    by_cases right : h.first≤v
    · exact right
    · exact False.elim (pr.2.2.2 v lt (by omega) h'.start.1)
  have ne : h.first≠v := by
    intro e
    have same := h'.start.2.2
    rw [←e,opp.2.2] at same
    cases d <;> contradiction
  by_cases right : h.back≤v
  · exact right
  · exact False.elim (skip v (by omega) (by omega) h'.start)

def Excursion.ticket {p t d} (h : A.Excursion p t d) (second : Bool) : Nat × Nat :=
  (if second then h.back else h.first,p)

theorem ticket_valid {p t d} (h : A.Excursion p t d) (second : Bool) :
    Excursion.ticket A h second ∈ A.switchSites := by
  rw [A.mem_switchSites]
  have both:=A.excursion_changes h
  cases second <;> simp_all [Excursion.ticket]

theorem tickets_separate {p t u d} (h : A.Excursion p t d) (q : A.Excursion p u d)
    {i j : Bool} (same : Excursion.ticket A h i=Excursion.ticket A q j) : t=u ∧ i=j := by
  have eq: (if i then h.back else h.first)=(if j then q.back else q.first) := (Prod.mk.inj same).1
  have lt: h.first<h.back := (A.excursion_info h).2.2.1
  have lt':q.first<q.back := (A.excursion_info q).2.2.1
  by_cases tu : t<u
  · have b:=A.excursion_separated h q tu
    cases i <;> cases j <;> simp_all <;> omega
  by_cases ut : u<t
  · have b:=A.excursion_separated q h ut
    cases i <;> cases j <;> simp_all <;> omega
  have sameTime : t=u := by omega
  subst u
  refine ⟨rfl,?_⟩
  cases i <;> cases j <;> simp_all


end
end DequeTraversal.Trace
