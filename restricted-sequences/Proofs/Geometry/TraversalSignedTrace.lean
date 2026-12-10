import Geometry.TraversalSignedTariffs
import Geometry.TraversalInwardPayments
import Audits.TraversalSignedPeaks

/-! The signed actual row, in physical key order. Terminal entries point left
and carry successor weight zero. A nonterminal arrow points to the side of
its genuine next nonsource pivot. -/
namespace DequeTraversal.Trace
open Classical
noncomputable section
variable {n : Nat} (A : Trace n)

def RayCell (t y : Nat) := A.Hit t y ∧ A.src t≠y
def actualSide (t y : Nat) := decide (A.src t<y)

theorem rayCell_spec {d t y} (h : A.RayHit d t y) : A.RayCell t y ∧ A.actualSide t y=d := by
  have side:=h.2
  cases d <;> simp [rayRank] at side <;> simp [RayCell,actualSide,h.1] <;> omega

theorem rayCell_side {t y} (h : A.RayCell t y) : A.RayHit (A.actualSide t y) t y := by
  refine ⟨h.1,?_⟩
  have ns:=h.2
  by_cases p : A.src t<y <;> simp [actualSide,p,rayRank] <;> omega

def trueRay (d : Bool) (t : Nat) := (List.range n).filter fun y=>decide (A.RayHit d t y)

@[simp] theorem mem_trueRay {d t y} : y∈A.trueRay d t ↔ A.RayHit d t y := by
  simp only [trueRay,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨(A.hit_live h.1).1,h⟩⟩

theorem trueRay_order (d : Bool) (t : Nat) : (A.trueRay d t).Pairwise (·<·) :=
  List.pairwise_lt_range.filter _

def laterCell (s y t : Nat) := s<t ∧ A.RayCell t y
def laterDate (s y : Nat) : Option Nat :=
  if present : ∃t,A.laterCell s y t then some (Classical.choose (leastDate present)) else none

theorem later_none {s y} : A.laterDate s y=none ↔ ∀t,s<t→¬A.RayCell t y := by
  by_cases present : ∃t,A.laterCell s y t
  · obtain ⟨t,lt,h⟩:=(show ∃t,A.laterCell s y t from present)
    simp only [laterDate,present,dite_true,reduceCtorEq,false_iff]
    exact fun no=>no t lt h
  · simp only [laterDate,present,dite_false,true_iff]
    exact fun t lt h=>present ⟨t,lt,h⟩

theorem later_some {s t y} (entry : A.RayCell s y) :
    A.laterDate s y=some t ↔ A.Previous s t y ∧ A.RayCell t y := by
  constructor
  · intro yes
    by_cases present : ∃t,A.laterCell s y t
    · have eq : Classical.choose (leastDate present)=t := by simpa [laterDate,present] using yes
      obtain ⟨real,first⟩:=Classical.choose_spec (leastDate present)
      rw [eq] at real first
      refine ⟨⟨entry.1,real.2.1,real.1,?_⟩,real.2⟩
      intro v sv vt hit
      exact first v vt ⟨sv,hit,(A.hit_live real.2.1).2 v vt⟩
    · simp [laterDate,present] at yes
  · rintro ⟨prev,h⟩
    have present : ∃u,A.laterCell s y u:=⟨t,prev.2.2.1,h⟩
    obtain ⟨real,first⟩:=Classical.choose_spec (leastDate present)
    let v:=Classical.choose (leastDate present)
    have eq : v=t := by
      rcases Nat.lt_trichotomy v t with lt|eq|lt
      · exact False.elim (prev.2.2.2 v real.1 lt real.2.1)
      · exact eq
      · exact False.elim (first t lt ⟨prev.2.2.1,h⟩)
    simpa [laterDate,present] using eq

def oldWeight (h : Nat→Nat) (t y : Nat) := min (h (A.sponsor (A.actualSide t y) t y)) (h y)

def nextWeight (h : Nat→Nat) (s y : Nat) : Nat :=
  ((A.laterDate s y).map fun t=>A.oldWeight h t y).getD 0

def facesRight (s y : Nat) : Bool :=
  ((A.laterDate s y).map fun t=>decide (y<A.src t)).getD false

def raySite (h : Nat→Nat) (s y : Nat) : DequeSignedRows.Site :=
  ⟨y+1,A.facesRight s y,A.oldWeight h s y,A.nextWeight h s y⟩

def signedRay (h : Nat→Nat) (d : Bool) (s : Nat) := (A.trueRay d s).map (A.raySite h s)

theorem raySite_order (h) (s : Nat) (d : Bool) : (A.signedRay h d s).Pairwise DequeSignedRows.byRank := by
  apply List.pairwise_map.mpr
  exact (A.trueRay_order d s).imp (by intros; dsimp [raySite,DequeSignedRows.byRank]; omega)

theorem real_adjacent {d : Bool} {s a b : Nat} (order : a<b)
    (ha : a∈A.trueRay d s) (hb : b∈A.trueRay d s)
    (empty : ∀z,a<z→z<b→z∉A.trueRay d s) : A.Adjacent s a b := by
  have u:=(A.mem_trueRay.mp ha).2
  have v:=(A.mem_trueRay.mp hb).2
  refine ⟨order,?_,(A.mem_trueRay.mp ha).1,(A.mem_trueRay.mp hb).1,?_⟩
  · cases d <;> simp [rayRank] at u v <;> omega
  · intro z az zb hz
    apply empty z az zb
    apply A.mem_trueRay.mpr
    refine ⟨hz,?_⟩
    cases d <;> simp [rayRank] at u v ⊢ <;> omega

theorem true_sponsor_bound {t y : Nat} (site : A.RayCell t y) :
    A.sponsor (A.actualSide t y) t y<n := by
  have tn:=A.hit_time site.1
  cases e : A.actualSide t y with
  | true => exact Nat.lt_of_le_of_lt (A.leftSponsor_le t y) (A.src_bound t tn)
  | false => exact rev_lt (Nat.lt_of_le_of_lt (A.mirror.leftSponsor_le _ _) (A.mirror.src_bound t tn))

theorem active_source {t y j : Nat} (site : A.RayCell t y)
    (high : j≤A.oldWeight (DequeGrid.Grid.logHeight A.growthWeight) t y) :
    A.src t∈A.highRanks (A.levelSet j) := by
  obtain ⟨sponsor,key⟩:=Nat.le_min.mp high
  exact A.high_rank_mem (A.rayCell_side site)
    (A.mem_levelSet.mpr ⟨(A.hit_live site.1).1,key⟩)
    (A.mem_levelSet.mpr ⟨A.true_sponsor_bound site,sponsor⟩)

theorem left_on_return {s t c y} (adj : A.Adjacent s c y) (entry : A.RayCell s y)
    (next : A.laterDate s y=some t) (towards : A.facesRight s y=false) :
    A.sponsor (A.actualSide t y) t y=c := by
  obtain ⟨pr,cell⟩:=(A.later_some entry).mp next
  have left : A.src t<y := by
    have ne:=cell.2
    simp [facesRight,next] at towards
    omega
  simp [actualSide,left]
  exact A.sponsor_delivers_right adj pr.2.2.1 pr.2.2.2 pr.2.1 left

theorem right_on_return {s t y c} (adj : A.Adjacent s y c) (entry : A.RayCell s y)
    (next : A.laterDate s y=some t) (towards : A.facesRight s y=true) :
    A.sponsor (A.actualSide t y) t y=c := by
  obtain ⟨pr,_⟩:=(A.later_some entry).mp next
  have right : y<A.src t := by simpa [facesRight,next] using towards
  have left : ¬ A.src t<y:=Nat.not_lt_of_gt right
  simpa [actualSide,left] using A.sponsor_delivers_left adj pr.2.2.1 pr.2.2.2 pr.2.1 right

def Grows (h : Nat→Nat) (t y : Nat) :=
  h (A.sponsor (A.actualSide t y) t y)<h y

/-- At a nonfinal site and its genuine outgoing neighbor, two growing
receiver cells force a unit of positive score at some integer level. -/
theorem growing_receipt {h : Nat→Nat} {s t y c : Nat}
    (next : A.laterDate s y=some t)
    (sponsor : A.sponsor (A.actualSide t y) t y=c)
    (old : A.Grows h s c) (new : A.Grows h t y) :
    ∃j,0<j ∧ j≤A.nextWeight h s y ∧ A.oldWeight h s c<j := by
  unfold Grows at old new
  rw [sponsor] at new
  refine ⟨h c,by omega,?_,?_⟩
  · simp [nextWeight,next,oldWeight,sponsor,Nat.min_eq_left (Nat.le_of_lt new)]
  · simp [oldWeight,Nat.min_eq_left (Nat.le_of_lt old),old]

/-- A loss at level j with a genuine delivered sponsor forces the old
target to be low. This also permits arbitrary waves of consecutive
contacts from the same side. -/
theorem low_of_loss {h : Nat→Nat} {s t y c j : Nat}
    (next : A.laterDate s y=some t)
    (sponsor : A.sponsor (A.actualSide t y) t y=c)
    (loss : A.nextWeight h s y<j) (neighbor : j≤A.oldWeight h s c) : h y<j := by
  have high:=(Nat.le_min.mp neighbor).2
  simp [nextWeight,next,oldWeight,sponsor] at loss
  omega

theorem reciprocal_positive {s a b j : Nat} {h : Nat→Nat}
    (adj : A.Adjacent s a b)
    (ra : A.RayCell s a) (rb : A.RayCell s b)
    (da : A.facesRight s a=true) (db : A.facesRight s b=false)
    {u v : Nat} (neA : A.laterDate s a=some u) (neB : A.laterDate s b=some v)
    (ha : j≤h a) (hb : j≤h b) :
    j≤A.nextWeight h s a ∧ j≤A.nextWeight h s b := by
  have left:=A.right_on_return adj ra neA da
  have right:=A.left_on_return adj rb neB db
  simpa [nextWeight,neA,neB,oldWeight,left,right] using And.intro (Nat.le_min.mpr ⟨hb,ha⟩) (Nat.le_min.mpr ⟨ha,hb⟩)

end
end DequeTraversal.Trace
