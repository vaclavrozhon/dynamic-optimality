import Geometry.TraversalSignedEnds
import Audits.TraversalSignedNeighbors

/-! Negative signed edges are charged to physical final recipients or to
an actual lower-activity key alongside a sampled high cohit on that ray. -/
namespace DequeTraversal.Trace
open Classical DequeSignedRows
noncomputable section
variable {n : Nat} (A : Trace n)

def FinalHigh (j t y : Nat) : Prop := y∈A.levelSet j ∧ A.laterDate t y=none

def LowBeside (left : Bool) (j t y : Nat) : Prop :=
  A.growthHeight y<j ∧ A.src t∈A.highRanks (A.levelSet j) ∧ A.SampleNeighbor left (A.levelSet j) (t,y)

def eventBit (p : Prop) : Int := if p then 1 else 0

theorem event_nonneg (p : Prop) : 0≤eventBit p := by unfold eventBit; split <;> decide

def lossFee (left : Bool) (j t : Nat) (s : Site) : Int :=
  if s.rank=0 then 0 else eventBit (A.FinalHigh j t (s.rank-1))+eventBit (A.LowBeside left j t (s.rank-1))

theorem lossFee_nonneg (left : Bool) (j t : Nat) (s : Site) : 0≤A.lossFee left j t s := by
  unfold lossFee;split
  · decide
  · apply Int.add_nonneg <;> apply event_nonneg

private theorem loss_on_neighbor {d left : Bool} {j t y c : Nat}
    (ym : y∈A.trueRay d t) (cm : c∈A.trueRay d t)
    (adj : if left then A.Adjacent t c y else A.Adjacent t y c)
    (direction : A.facesRight t y= !left)
    (down : A.nextWeight A.growthHeight t y<j) (hi : j≤A.oldWeight A.growthHeight t c) :
    A.FinalHigh j t y ∨ A.LowBeside left j t y := by
  have yr:=(A.rayCell_spec (A.mem_trueRay.mp ym)).1
  have cr:=(A.rayCell_spec (A.mem_trueRay.mp cm)).1
  have ch:=A.mem_levelSet.mpr ⟨(A.hit_live cr.1).1,(Nat.le_min.mp hi).2⟩
  have witness : A.SampleNeighbor left (A.levelSet j) (t,y) := ⟨c,ch,adj⟩
  have gate:=A.active_source cr hi
  by_cases light : A.growthHeight y<j
  · exact Or.inr ⟨light,gate,witness⟩
  · refine Or.inl ⟨A.mem_levelSet.mpr ⟨(A.hit_live yr.1).1,by change j≤A.growthHeight y;omega⟩,?_⟩
    cases dest:A.laterDate t y with
    | none => rfl
    | some u =>
      have delivery : A.sponsor (A.actualSide u y) u y=c := by
        cases left with
        | false => exact A.right_on_return (by simpa using adj) yr dest (by simpa using direction)
        | true => exact A.left_on_return (by simpa using adj) yr dest (by simpa using direction)
      exact False.elim (light (A.low_of_loss dest delivery down hi))

private theorem pays_one {left : Bool} {j t y : Nat}
    (covered : A.FinalHigh j t y ∨ A.LowBeside left j t y) :
    1≤A.lossFee left j t (A.layerSite A.growthHeight j t y) := by
  have zero := event_nonneg (A.FinalHigh j t y)
  have other := event_nonneg (A.LowBeside left j t y)
  rcases covered with h|h
  · simp [lossFee,layerSite,cutLevel,raySite,eventBit,h] at ⊢ other;omega
  · simp [lossFee,layerSite,cutLevel,raySite,eventBit,h] at ⊢ zero;omega

private theorem one_loss {d} {j t x y : Nat}
    (adj : Consecutive (A.trueRay d t) x y) :
    negative (A.layerSite A.growthHeight j t x,A.layerSite A.growthHeight j t y)≤
    A.lossFee false j t (A.layerSite A.growthHeight j t x)+A.lossFee true j t (A.layerSite A.growthHeight j t y) := by
  have xy:=A.real_adjacent adj.lt adj.first adj.second (fun z xz zy mem=>adj.noMiddle z mem xz zy)
  have nx:=A.lossFee_nonneg false j t (A.layerSite A.growthHeight j t x)
  have ny:=A.lossFee_nonneg true j t (A.layerSite A.growthHeight j t y)
  cases dx:A.facesRight t x <;> cases dy:A.facesRight t y
  all_goals conv => lhs; simp only [negative,residual,layerSite,cutLevel,raySite,dx,dy]
  case false.false =>
    by_cases lo : A.nextWeight A.growthHeight t y<j
    · by_cases hi : j≤A.oldWeight A.growthHeight t x
      · have p:=A.pays_one (A.loss_on_neighbor (left:=true) adj.second adj.first (by simpa using xy) (by simpa using dy) lo hi)
        simp only [ite_eq_right (Nat.not_le_of_lt lo),ite_eq_left hi] at ⊢
        change _≤A.lossFee false j t (A.layerSite A.growthHeight j t x)+A.lossFee true j t (A.layerSite A.growthHeight j t y)
        omega
      · simp only [ite_eq_right (Nat.not_le_of_lt lo),ite_eq_right hi] at ⊢
        change _≤A.lossFee false j t (A.layerSite A.growthHeight j t x)+A.lossFee true j t (A.layerSite A.growthHeight j t y)
        omega
    · have later:=Nat.le_of_not_gt lo
      split <;> split <;> first | omega | simp_all
  case false.true => omega
  case true.false => omega
  case true.true =>
    by_cases lo : A.nextWeight A.growthHeight t x<j
    · by_cases hi : j≤A.oldWeight A.growthHeight t y
      · have p:=A.pays_one (A.loss_on_neighbor (left:=false) adj.first adj.second (by simpa using xy) (by simpa using dx) lo hi)
        simp only [ite_eq_right (Nat.not_le_of_lt lo),ite_eq_left hi] at ⊢
        change _≤A.lossFee false j t (A.layerSite A.growthHeight j t x)+A.lossFee true j t (A.layerSite A.growthHeight j t y)
        omega
      · simp only [ite_eq_right (Nat.not_le_of_lt lo),ite_eq_right hi] at ⊢
        change _≤A.lossFee false j t (A.layerSite A.growthHeight j t x)+A.lossFee true j t (A.layerSite A.growthHeight j t y)
        omega
    · have later:=Nat.le_of_not_gt lo
      split <;> split <;> first | omega | simp_all

theorem loss_per_ray (d : Bool) (j t : Nat) :
    total (edges leftEnd rightEnd (A.layerRay A.growthHeight j d t)) negative≤
    total (A.trueRay d t) (fun y=>eventBit (A.FinalHigh j t y)+eventBit (A.LowBeside false j t y)+
      (eventBit (A.FinalHigh j t y)+eventBit (A.LowBeside true j t y))) := by
  have eq:=pointwise_edges (A.layerSite A.growthHeight j t) leftEnd rightEnd (A.trueRay_order d t)
    negative (A.lossFee false j t) (A.lossFee true j t) (by
      intro s
      have non:=A.lossFee_nonneg true j t s
      have z : A.lossFee false j t leftEnd=0:=by simp [lossFee,leftEnd]
      rw [z]
      cases side:s.rightward <;> simp [negative,residual,leftEnd,side] <;> omega) (by
      intro s
      have non:=A.lossFee_nonneg false j t s
      have z : A.lossFee true j t rightEnd=0:=by simp [lossFee,rightEnd]
      rw [z]
      cases side:s.rightward <;> simp [negative,residual,rightEnd,side] <;> omega) (fun _ _ a=>A.one_loss a)
  simpa [layerRay,total,List.map_map,Function.comp_def,lossFee,layerSite,cutLevel,raySite,leftEnd,rightEnd] using eq

def markedRay (d : Bool) (p : Nat→Nat→Prop) (ds : List Nat) :=
  ds.flatMap fun t=>((A.trueRay d t).filter (fun y=>decide (p t y))).map (fun y=>(t,y))

@[simp] theorem mem_markedRay {d : Bool} {p : Nat→Nat→Prop} {ts : List Nat} {t y : Nat} :
    (t,y)∈A.markedRay d p ts ↔ t∈ts ∧ A.RayHit d t y ∧ p t y := by
  simp [markedRay]

theorem markedRay_nodup (d : Bool) (p : Nat→Nat→Prop) {ts : List Nat} (nd : ts.Nodup) :
    (A.markedRay d p ts).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    apply List.pairwise_map.mpr
    exact ((List.nodup_range.filter _).filter _).imp (fun {a b} ne eq=>ne (Prod.mk.inj eq).2)
  · apply List.Pairwise.imp _ nd
    intro t u ht a ha b hb same
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp ha
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hb
    exact ht (Prod.mk.inj same).1

theorem markedRay_sum (d : Bool) (p : Nat→Nat→Prop) (ds : List Nat) :
    total ds (fun t=>total (A.trueRay d t) (fun y=>eventBit (p t y)))=((A.markedRay d p ds).length:Int) := by
  have per (xs : List Nat) (q : Nat→Prop) : total xs (fun y=>eventBit (q y))=
      (((xs.filter (fun y=>decide (q y))).length):Int) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h:q x <;> simp [total,eventBit,h] at ih ⊢ <;>omega
  induction ds with
  | nil => rfl
  | cons t ds ih =>
    change total (A.trueRay d t) (fun y=>eventBit (p t y))+total ds _=_
    simp only [markedRay,List.flatMap_cons,List.length_append,List.length_map,Int.natCast_add]
    rw [per,ih]
    rfl

theorem filtered_loss_low (d left : Bool) (j : Nat) :
    (A.markedRay d (A.LowBeside left j) (List.range n)).length≤levelPrice n A.growthWeight j := by
  let L:=A.markedRay d (A.LowBeside left j) (List.range n)
  have real (e : Nat×Nat) (m:e∈L) := (A.mem_markedRay.mp m).2
  apply A.negative_level_bound (d:= !d) (left:=left) L (A.markedRay_nodup _ _ List.nodup_range)
  · intro e m;simpa using (real e m).1
  · exact fun e m=>(real e m).2.2.1
  · exact fun e m=>(real e m).2.1
  · exact fun e m=>(real e m).2.2.2

theorem filtered_loss_final (d : Bool) (j : Nat) :
    (A.markedRay d (A.FinalHigh j) (List.range n)).length≤(A.levelSet j).length := by
  let L:=A.markedRay d (A.FinalHigh j) (List.range n)
  have real (e : Nat×Nat) (m:e∈L) := (A.mem_markedRay.mp m).2
  have nd : (L.map Prod.snd).Nodup:=List.pairwise_map.mpr
    ((A.markedRay_nodup d _ List.nodup_range).imp_of_mem (by
      intro a b ma mb diff same
      have ae:=real a ma
      have be:=real b mb
      have ac:=(A.rayCell_spec ae.1).1
      have bc:=(A.rayCell_spec be.1).1
      have an:=A.later_none.mp ae.2.2
      have bn:=A.later_none.mp be.2.2
      rw [same] at ac an
      rcases Nat.lt_trichotomy a.1 b.1 with lt|eq|gt
      · exact an _ lt bc
      · exact diff (Prod.ext eq same)
      · exact bn _ gt ac))
  have less:=nd.length_le_of_subset (show L.map Prod.snd⊆A.levelSet j by
    intro y my;obtain ⟨e,me,rfl⟩:=List.mem_map.mp my;exact (real e me).2.1)
  simpa [L] using less

private theorem loss_dates (d : Bool) (j : Nat) (ts : List Nat) :
    total ts (fun t=>total (edges leftEnd rightEnd (A.layerRay A.growthHeight j d t)) negative)≤
      ((A.markedRay d (A.FinalHigh j) ts).length:Int)*2+
      (A.markedRay d (A.LowBeside false j) ts).length+(A.markedRay d (A.LowBeside true j) ts).length := by
  have fee:=int_le_sum ts _ _ (fun t _=>A.loss_per_ray d j t)
  simp only [sum_add] at fee
  rw [A.markedRay_sum,A.markedRay_sum,A.markedRay_sum] at fee
  omega

theorem total_negative_level (j : Nat) :
    raysTotal (A.table A.growthHeight j) negative≤
      4*((A.levelSet j).length:Int)+4*(levelPrice n A.growthWeight j:Int) := by
  have splitRays (ts : List Nat) :
      raysTotal (ts.flatMap (fun t=>[A.layerRay A.growthHeight j false t,A.layerRay A.growthHeight j true t])) negative=
      total ts (fun t=>total (edges leftEnd rightEnd (A.layerRay A.growthHeight j false t)) negative)+
      total ts (fun t=>total (edges leftEnd rightEnd (A.layerRay A.growthHeight j true t)) negative) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [raysTotal,List.flatMap_cons,List.cons_append,List.nil_append,total,List.map_cons,List.sum_cons] at ih ⊢
      omega
  rw [table,splitRays]
  have left:=A.loss_dates false j (List.range n)
  have right:=A.loss_dates true j (List.range n)
  have lf:=A.filtered_loss_final false j
  have rf:=A.filtered_loss_final true j
  have ll:=A.filtered_loss_low false false j
  have lr:=A.filtered_loss_low false true j
  have rl:=A.filtered_loss_low true false j
  have rr:=A.filtered_loss_low true true j
  omega

end
end DequeTraversal.Trace
