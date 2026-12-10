import Geometry.TraversalSignedLosses
import Audits.TraversalSignedJunctions

/-! Recover the charged physical endpoint of a deficient inward turn.
Between two such turns lies the actual sampled high key provided by
the signed row, and their endpoint intervals are disjoint. -/
namespace DequeTraversal.Trace
open Classical DequeSignedRows
noncomputable section
variable {n : Nat} (A : Trace n)

def badRow (d : Bool) (j t : Nat) :=
  badPairs false leftEnd (A.layerRay A.growthHeight j d t)

theorem badRow_length (d : Bool) (j t : Nat) :
    discarded (A.layerRay A.growthHeight j d t)=((A.badRow d j t).length:Int) := by
  simp [badRow,discarded,trim_bad_stop]

theorem actualRow_sorted (d : Bool) (j t : Nat) :
    (leftEnd::A.layerRay A.growthHeight j d t).Pairwise strictlyByRank := by
  apply List.pairwise_cons.mpr
  constructor
  · intro s ms
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp ms
    simp [strictlyByRank,leftEnd,layerSite,cutLevel,raySite]
  · apply List.pairwise_map.mpr
    exact (A.trueRay_order d t).imp (fun h=>by simpa [strictlyByRank,layerSite,cutLevel,raySite])

private theorem high_member {j t y : Nat} (site : A.RayCell t y)
    (hi : 0<(A.layerSite A.growthHeight j t y).old) :
    y∈A.levelSet j ∧ A.src t∈A.highRanks (A.levelSet j) := by
  have lim : j≤A.oldWeight A.growthHeight t y := by
    by_cases h:j≤A.oldWeight A.growthHeight t y
    · exact h
    · simp [layerSite,cutLevel,raySite,h] at hi
  exact ⟨A.mem_levelSet.mpr ⟨(A.hit_live site.1).1,(Nat.le_min.mp lim).2⟩,A.active_source site lim⟩

private theorem positive_real {d : Bool} {j t : Nat} {s : Site}
    (member : s∈leftEnd::A.layerRay A.growthHeight j d t) (pos : 0<s.old) :
    ∃y,s=A.layerSite A.growthHeight j t y ∧ y∈A.levelSet j ∧ A.src t∈A.highRanks (A.levelSet j) := by
  rcases List.mem_cons.mp member with rfl|inRow
  · contradiction
  · obtain ⟨y,ym,rfl⟩:=List.mem_map.mp inRow
    exact ⟨y,rfl,A.high_member (A.rayCell_spec (A.mem_trueRay.mp ym)).1 pos⟩

theorem badRow_source {d : Bool} {j t : Nat} {e : Site×Site} (m:e∈A.badRow d j t) :
    A.src t∈A.highRanks (A.levelSet j) := by
  have ord:=(A.actualRow_sorted d j t).imp (fun h=>Nat.le_of_lt h)
  obtain ⟨s,mem,pos,_,_⟩:=previous_witness (ord:=ord) m
  exact (A.positive_real mem pos).choose_spec.2.2

theorem badRow_edge {d : Bool} {j t : Nat} {e : Site×Site} (m:e∈A.badRow d j t) :
    ∃x y,Consecutive (A.trueRay d t) x y ∧
      e=(A.layerSite A.growthHeight j t x,A.layerSite A.growthHeight j t y) := by
  have m':e∈badPairs false leftEnd (A.layerRay A.growthHeight j d t++[rightEnd]) := by
    simpa only [trim_bad_stop,badRow] using m
  obtain ⟨inS,fl,_⟩:=bad_is_inward m'
  rw [steps_last] at inS
  rcases edge_origin _ _ _ (A.trueRay_order d t) inS with l|r|full
  · simp [l,falling,leftEnd] at fl
  · simp [r,falling,rightEnd] at fl
  · exact full

def billedTarget (j t : Nat) (e : Site×Site) :=
  let x:=e.1.rank-1
  let y:=e.2.rank-1
  if A.growthHeight x<j then x else if A.growthHeight y<j then y
  else if A.laterDate t x=none then x else y

@[simp] theorem layerSite_rank (h : Nat→Nat) (j t y : Nat) : (A.layerSite h j t y).rank=y+1:=rfl

theorem bill_target {d : Bool} {j t : Nat} {e : Site×Site} (m:e∈A.badRow d j t) :
    let y:=A.billedTarget j t e
    A.RayHit d t y ∧ e.1.rank≤y+1 ∧ y+1≤e.2.rank ∧
      (A.growthHeight y<j ∨ A.FinalHigh j t y) := by
  obtain ⟨a,b,adj,rfl⟩:=A.badRow_edge m
  have aa:=A.mem_trueRay.mp adj.first
  have bb:=A.mem_trueRay.mp adj.second
  have order:=adj.lt
  have xy:=A.real_adjacent adj.lt adj.first adj.second (fun z az zb mem=>adj.noMiddle z mem az zb)
  have facts:=bad_is_inward m
  have dirs : A.facesRight t a=true ∧ A.facesRight t b=false := by
    simpa [falling,layerSite,cutLevel,raySite] using facts.2.1
  have gaps:=facts.2.2
  dsimp only
  simp only [billedTarget,layerSite_rank,Nat.add_sub_cancel]
  by_cases lowA:A.growthHeight a<j
  · simpa [lowA,aa] using (show a≤b by omega)
  · by_cases lowB:A.growthHeight b<j
    · simpa [lowA,lowB,bb] using (show a≤b by omega)
    · have highA:=A.mem_levelSet.mpr ⟨(A.hit_live aa.1).1,show j≤A.growthHeight a by omega⟩
      have highB:=A.mem_levelSet.mpr ⟨(A.hit_live bb.1).1,show j≤A.growthHeight b by omega⟩
      cases na:A.laterDate t a with
      | none => simp [lowA,lowB,FinalHigh,highA,na,aa,Nat.le_of_lt order]
      | some u =>
        cases nb:A.laterDate t b with
        | none => simp [lowA,lowB,FinalHigh,highB,nb,bb,Nat.le_of_lt order]
        | some v =>
          obtain ⟨oa,ob⟩:=A.reciprocal_positive (h:=A.growthHeight) xy (A.rayCell_spec aa).1 (A.rayCell_spec bb).1
            dirs.1 dirs.2 na nb (Nat.le_of_not_gt lowA) (Nat.le_of_not_gt lowB)
          simp [layerSite,cutLevel,raySite,oa,ob] at gaps

private theorem compare_members {α : Type} {R : α→α→Prop} {a b : α} {xs : List α}
    (ordered : xs.Pairwise R) (ha:a∈xs) (hb:b∈xs) : a=b ∨ R a b ∨ R b a := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨front,tail⟩:=List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ha with rfl|ma <;> rcases List.mem_cons.mp hb with rfl|mb
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (front _ mb))
    · exact Or.inr (Or.inr (front _ ma))
    · exact ih tail ma mb

def turnKeys (d : Bool) (j t : Nat) :=
  (A.badRow d j t).map (A.billedTarget j t)

theorem turnKeys_order (d : Bool) (j t : Nat) : (A.turnKeys d j t).Pairwise (·<·) := by
  apply List.pairwise_map.mpr
  apply (badPairs_spaced false (A.actualRow_sorted d j t)).imp_of_mem
  intro e f em fm gap
  have left:=(A.bill_target em).2.2.1
  have right:=(A.bill_target fm).2.1
  omega

theorem turnKeys_facts {d : Bool} {j t y : Nat} (m:y∈A.turnKeys d j t) :
    A.RayHit d t y ∧ A.src t∈A.highRanks (A.levelSet j) ∧ (A.growthHeight y<j ∨ A.FinalHigh j t y) := by
  obtain ⟨e,mem,rfl⟩:=List.mem_map.mp m
  have y:=A.bill_target mem
  exact ⟨y.1,A.badRow_source mem,y.2.2.2⟩

theorem turnKeys_distinct_bins {d : Bool} {j t a b : Nat} (ma:a∈A.turnKeys d j t) (mb:b∈A.turnKeys d j t)
    (la:A.growthHeight a<j) (lb:A.growthHeight b<j)
    (same : ReturnGraph.rankPart (A.levelSet j) a=ReturnGraph.rankPart (A.levelSet j) b) : a=b := by
  obtain ⟨e,em,rfl⟩:=List.mem_map.mp ma
  obtain ⟨f,fm,rfl⟩:=List.mem_map.mp mb
  have ord:=(A.actualRow_sorted d j t).imp (fun h=>Nat.le_of_lt h)
  have fee (p q : Site×Site) (pm:p∈A.badRow d j t) (qm:q∈A.badRow d j t)
      (lp:A.growthHeight (A.billedTarget j t p)<j)
      (lq:A.growthHeight (A.billedTarget j t q)<j)
      (sep:separated (leftEnd::A.layerRay A.growthHeight j d t) p q) :
      ReturnGraph.rankPart (A.levelSet j) (A.billedTarget j t p)<ReturnGraph.rankPart (A.levelSet j) (A.billedTarget j t q) := by
    obtain ⟨s,inS,pos,one,two⟩:=sep
    obtain ⟨key,eq,hi,_⟩:=A.positive_real inS pos
    have hr: j≤A.growthHeight key:=(A.mem_levelSet.mp hi).2
    rw [eq,A.layerSite_rank] at one two
    have lo:=(A.bill_target pm).2.2.1
    have up:=(A.bill_target qm).2.1
    have ltk:A.billedTarget j t p<key := by
      by_cases equal:A.billedTarget j t p=key
      · rw [equal] at lp;omega
      · omega
    have klt:key≤A.billedTarget j t q:=by omega
    exact Nat.lt_of_lt_of_le (ReturnGraph.rankPart_strict (A.levelSet_distinct j) ltk (Or.inr hi))
                             (ReturnGraph.rankPart_nondecreasing (A.levelSet_distinct j) klt)
  rcases compare_members (separated_bad false ord) em fm with eq|ef|fe
  · rw [eq]
  · have wrong:=fee e f em fm la lb ef;omega
  · have wrong:=fee f e fm em lb la fe;omega

def turnCells (d : Bool) (j : Nat) (ds : List Nat) :=
  ds.flatMap (fun t=>(A.turnKeys d j t).map (fun y=>(t,y)))

@[simp] theorem mem_turnCells {d j ds t y} :
    (t,y)∈A.turnCells d j ds ↔ t∈ds ∧ y∈A.turnKeys d j t := by simp [turnCells]

theorem turnCells_nodup (d : Bool) (j : Nat) {ts : List Nat} (nd : ts.Nodup) :
    (A.turnCells d j ts).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro t _
    apply List.pairwise_map.mpr
    exact (A.turnKeys_order d j t).imp (fun lt eq=>Nat.ne_of_lt lt (Prod.mk.inj eq).2)
  · apply List.Pairwise.imp _ nd
    intro t u ht a ha b hb same
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp ha
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hb
    exact ht (Prod.mk.inj same).1

theorem turn_budget (d : Bool) (j : Nat) :
    (A.turnCells d j (List.range n)).length≤levelPrice n A.growthWeight j+(A.levelSet j).length := by
  let cells:=A.turnCells d j (List.range n)
  let low:=cells.filter (fun e=>decide (A.growthHeight e.2<j))
  let high:=A.markedRay d (A.FinalHigh j) (List.range n)
  have facts (e : Nat×Nat) (m:e∈low) : e.2∈A.turnKeys d j e.1 ∧ A.growthHeight e.2<j := by
    obtain ⟨hit,l⟩:=List.mem_filter.mp m
    exact ⟨(A.mem_turnCells.mp hit).2,of_decide_eq_true l⟩
  have cap : low.length≤levelPrice n A.growthWeight j := by
    apply A.junction_level_bound (d:= !d) low ((A.turnCells_nodup _ _ List.nodup_range).filter _)
    · intro e m;simpa using (A.turnKeys_facts (facts e m).1).1
    · exact fun e m=>(A.turnKeys_facts (facts e m).1).2.1
    · exact fun e m=>(facts e m).2
    · intro a ma b mb eq same
      have av:=facts a ma
      rw [eq] at av
      exact A.turnKeys_distinct_bins av.1 (facts b mb).1 av.2 (facts b mb).2 same
  have sub : cells⊆low++high := by
    intro e me
    obtain ⟨t,y⟩:=e
    have m:=A.mem_turnCells.mp me
    rcases (A.turnKeys_facts m.2).2.2 with small|final
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨me,decide_eq_true small⟩)
    · exact List.mem_append_right _ (A.mem_markedRay.mpr ⟨m.1,(A.turnKeys_facts m.2).1,final⟩)
  have sum:=(A.turnCells_nodup d j List.nodup_range).length_le_of_subset sub
  have finish:high.length≤(A.levelSet j).length:=A.filtered_loss_final d j
  simp only [List.length_append] at sum
  omega

theorem total_discarded_level (j : Nat) :
    total (A.table A.growthHeight j) discarded≤
      2*(levelPrice n A.growthWeight j:Int)+2*((A.levelSet j).length:Int) := by
  have splitRows (ts : List Nat) :
      total (ts.flatMap (fun t=>[A.layerRay A.growthHeight j false t,A.layerRay A.growthHeight j true t])) discarded=
      ((A.turnCells false j ts).length:Int)+(A.turnCells true j ts).length := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change discarded (A.layerRay A.growthHeight j false t)+
        (discarded (A.layerRay A.growthHeight j true t)+total (ts.flatMap _) discarded)=_
      simp only [badRow_length,turnCells,List.flatMap_cons,List.length_append,List.length_map,
        turnKeys,Int.natCast_add] at ih ⊢
      omega
  rw [table,splitRows]
  have l:=A.turn_budget false j
  have r:=A.turn_budget true j
  omega

theorem signed_positive_level {j : Nat} (pos : 0<j) :
    raysTotal (A.table A.growthHeight j) positive≤
      8*(levelPrice n A.growthWeight j:Int)+56*((A.levelSet j).length:Int) := by
  have raw:=A.real_grid_level pos
  have neg:=A.total_negative_level j
  have junction:=A.total_discarded_level j
  have ends:=A.endFee_budget j
  omega

#print axioms signed_positive_level
end
end DequeTraversal.Trace
