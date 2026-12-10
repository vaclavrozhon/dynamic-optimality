import Geometry.TraversalSignedCoverage

/-! A finite, unconditional characterization of actual generalized split
cost through the number of genuine changes of source direction. -/
namespace DequeTraversal.Trace
open Classical DequeSignedRows
noncomputable section
variable {n : Nat} (A : Trace n)

private theorem signed_sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α→β→Int) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [total] using ih
  | cons x xs ih =>
    change total ys (f x)+total xs _=total ys (fun y=>f x y+total xs (fun z=>f z y))
    rw [sum_add,ih]

private theorem real_edges_map (xs : List Site) (a b : Site) (j : Nat) :
    (edges a b xs).map (cutEdge j)=edges (cutLevel j a) (cutLevel j b) (xs.map (cutLevel j)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons s xs ih => simp [edges,cutEdge] at ih ⊢;exact ih s

private theorem ray_level_mass (d : Bool) (j t : Nat) (pos:0<j) :
    total (edges leftEnd rightEnd (A.signedRay A.growthHeight d t)) (fun e=>positive (cutEdge j e))=
    total (edges leftEnd rightEnd (A.layerRay A.growthHeight j d t)) positive := by
  have l:cutLevel j leftEnd=leftEnd:=by simp [cutLevel,leftEnd,Nat.not_le_of_lt pos]
  have r:cutLevel j rightEnd=rightEnd:=by simp [cutLevel,rightEnd,Nat.not_le_of_lt pos]
  have lay : (A.signedRay A.growthHeight d t).map (cutLevel j)=A.layerRay A.growthHeight j d t := by
    simp [signedRay,layerRay,layerSite,List.map_map,Function.comp_def]
  rw [←lay,←l,←r]
  have e:=real_edges_map (A.signedRay A.growthHeight d t) leftEnd rightEnd j
  rw [l,r] at e
  simp only [l,r]
  rw [←e];simp [total,List.map_map,Function.comp_def]

def rayMass (d : Bool) (t : Nat) :=
  total (edges leftEnd rightEnd (A.signedRay A.growthHeight d t)) (positiveMass A.heightCap)

private theorem all_ray_mass :
    total (List.range n) (A.rayMass false)+total (List.range n) (A.rayMass true)=
    total (List.range A.heightCap) (fun i=>raysTotal (A.table A.growthHeight (i+1)) positive) := by
  let one (d : Bool) (i t : Nat):=total (edges leftEnd rightEnd (A.layerRay A.growthHeight (i+1) d t)) positive
  have per (d : Bool) (t : Nat) : A.rayMass d t=total (List.range A.heightCap) (fun i=>one d i t) := by
    unfold rayMass positiveMass
    rw [signed_sum_swap]
    simp only [total]
    apply congrArg List.sum;apply List.map_congr_left
    intro i _;exact A.ray_level_mass d _ t (by omega)
  have combine (i : Nat) (ts : List Nat) :
      total ts (one false i)+total ts (one true i)=
        raysTotal (ts.flatMap (fun t=>[A.layerRay A.growthHeight (i+1) false t,A.layerRay A.growthHeight (i+1) true t])) positive := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [total,raysTotal,one,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have asRows (d : Bool) : total (List.range n) (A.rayMass d)=total (List.range A.heightCap) (fun i=>total (List.range n) (one d i)) := by
    have fn:A.rayMass d=fun t=>total (List.range A.heightCap) (fun i=>one d i t):=funext (per d)
    rw [fn,signed_sum_swap]
  rw [asRows false,asRows true]
  rw [←sum_add]
  simp only [total]
  apply congrArg List.sum;apply List.map_congr_left
  intro i _;exact combine i _

private theorem int_scale (xs : List Nat) (a : Int) (f : Nat→Int) :
    total xs (fun i=>a*f i)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => change a*f x+total xs _=a*(f x+total xs _);rw [ih,Int.mul_add]

private theorem int_natural (xs : List Nat) (f : Nat→Nat) :
    total xs (fun i=>(f i:Int))=(DequeGrid.total xs f:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x:Int)+total xs _=((f x+DequeGrid.total xs f:Nat):Int)
    rw [ih,Int.natCast_add]

def receiptFactor := 8*(24*DequeTraversalCorner.rectangleCoefficient)*3+56*3

private theorem total_signed_mass_bound :
    total (List.range n) (A.rayMass false)+total (List.range n) (A.rayMass true)≤
      (receiptFactor:Int)*DequeGrid.total (List.range n) A.growthWeight := by
  rw [A.all_ray_mass]
  have lev:=int_le_sum (List.range A.heightCap) _ _ (fun i _=>A.signed_positive_level (j:=i+1) (by omega))
  rw [sum_add,int_scale,int_scale,int_natural,int_natural] at lev
  have prices:=A.total_level_price A.heightCap
  have high:=highAt_budget n A.heightCap A.growthWeight
  have hh:DequeGrid.total (List.range A.heightCap) (fun i=>(A.levelSet (i+1)).length)≤
      DequeGrid.total (List.range A.heightCap) (fun i=>(2^(i+1)+1)*(A.levelSet (i+1)).length) := by
    apply DequeGrid.le_sum
    intro i _;apply Nat.le_mul_of_pos_left;exact Nat.succ_pos _
  have hsum:=Nat.le_trans hh high
  unfold receiptFactor
  have priceCast: (DequeGrid.total (List.range A.heightCap) (fun i=>levelPrice n A.growthWeight (i+1)):Int)
      ≤((24*DequeTraversalCorner.rectangleCoefficient:Int))*(3*DequeGrid.total (List.range n) A.growthWeight):=by exact_mod_cast prices
  let c:Int:=24*(DequeTraversalCorner.rectangleCoefficient:Int)
  let w:Int:=DequeGrid.total (List.range n) A.growthWeight
  have algebra: 8*(c*(3*w))+56*(3*w)=(8*c*3+56*3)*w := by rw [Int.add_mul];ac_rfl
  simp only [Int.natCast_add,Int.natCast_mul]
  change _≤(8*c*3+56*3)*w
  rw [←algebra]
  change _≤c*(3*w) at priceCast
  change _≤8*(c*(3*w))+56*(3*(DequeGrid.total (List.range n) A.growthWeight:Int))
  omega

private def countRay (d : Bool) (ds : List Nat) := total ds (fun t=>((A.trueRay d t).length:Int))

private theorem source_ray_budget (d : Bool) :
    A.countRay d (List.range n) ≤4*n+
      4*(((A.markedRay d A.OldBad (List.range n)).length:Int)+(A.markedRay d A.NextBad (List.range n)).length)+
      total (List.range n) (A.rayMass d) := by
  have localFee (t : Nat) := A.one_real_ray d t
  have sum:=int_le_sum (List.range n) _ _ (fun t _=>localFee t)
  simp only [sum_add,int_scale,sum_add,A.markedRay_sum] at sum
  have k (xs : List Nat) : total xs (fun _=>4)=4*(xs.length:Int) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change 4+total xs _=4*(xs.length+1:Nat)
      simp only [Int.natCast_succ];omega
  rw [k,List.length_range] at sum
  exact sum

private theorem degree_le_rays (ts : List Nat) :
    (A.degreeOfDates ts:Int)≤ts.length+A.countRay false ts+A.countRay true ts := by
  have per (t : Nat) : (A.touchedRanks t).length≤1+(A.trueRay false t).length+(A.trueRay true t).length := by
    let other:=[A.src t]++A.trueRay false t++A.trueRay true t
    have sub:A.touchedRanks t⊆other := by
      intro y m
      have hh:=A.touchedRanks_mem.mp m
      by_cases same:A.src t=y
      · apply List.mem_append_left;apply List.mem_append_left;simp [same]
      · have r:=A.rayCell_side (show A.RayCell t y from ⟨hh,same⟩)
        cases side:A.actualSide t y with
        | false => apply List.mem_append_left;apply List.mem_append_right;exact A.mem_trueRay.mpr (side ▸ r)
        | true => apply List.mem_append_right;exact A.mem_trueRay.mpr (side ▸ r)
    have nd:(A.touchedRanks t).Nodup:=List.nodup_range.filter _
    have lim:=nd.length_le_of_subset sub
    simp [other] at lim;omega
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    have h:=per t
    simp only [degreeOfDates,countRay,total,List.map_cons,List.sum_cons,List.length_cons,
      Int.natCast_add,Int.natCast_succ] at ih ⊢
    omega

def switchFactor := 17+(24*3)*growthConstant+receiptFactor

/-- Absolute bound for every literal independent-cutoff trace. No ordered
matrix or sparse-tree estimates are assumed by this theorem. -/
theorem cost_le_switches :
    A.degreeOfDates (List.range n)≤switchFactor*(n+A.switchSites.length) := by
  let w:=DequeGrid.total (List.range n) A.growthWeight
  have bm:=A.total_signed_mass_bound
  have both (d : Bool):=A.source_ray_budget d
  have l:=both false
  have r:=both true
  have lo:=A.bad_mass false
  have ro:=A.bad_mass true
  have ln:=A.next_bad_mass false
  have rn:=A.next_bad_mass true
  have degree:=A.degree_le_rays (List.range n)
  rw [List.length_range] at degree
  rw [←A.growthWeight_eq_switchSites]
  change A.degreeOfDates (List.range n)≤switchFactor*(n+w)
  change _≤growthConstant*(2*n+3*w) at lo ro
  change _≤(receiptFactor:Int)*w at bm
  have raw:(A.degreeOfDates (List.range n):Int)≤17*n+24*((growthConstant:Int)*((2*n+3*w:Nat):Int))+(receiptFactor:Int)*w := by
    have lo':((A.markedRay false A.OldBad (List.range n)).length:Int)≤(growthConstant:Int)*((2*n+3*w:Nat):Int):=by exact_mod_cast lo
    have ro':((A.markedRay true A.OldBad (List.range n)).length:Int)≤(growthConstant:Int)*((2*n+3*w:Nat):Int):=by exact_mod_cast ro
    omega
  have bigger : 2*n+3*w≤3*(n+w):=by omega
  have mult:=Nat.mul_le_mul_left growthConstant bigger
  have nn:=Nat.mul_le_mul_left receiptFactor (show w≤n+w by omega)
  have full:(A.degreeOfDates (List.range n))≤17*n+24*(growthConstant*(2*n+3*w))+receiptFactor*w:=by exact_mod_cast raw
  calc _≤17*(n+w)+24*(growthConstant*(3*(n+w)))+receiptFactor*(n+w) := by omega
       _=switchFactor*(n+w) := by unfold switchFactor;rw [Nat.add_mul,Nat.add_mul];ac_rfl

/-- A changed direction is itself an actual nonsource contact. -/
theorem switches_le_cost : A.switchSites.length≤A.degreeOfDates (List.range n) := by
  have sub:A.switchSites⊆A.cellsOn (List.range n) := by
    intro e m
    obtain ⟨t,prev,_⟩:=(A.mem_switchSites e).mp m
    exact A.cellsOn_mem.mpr ⟨List.mem_range.mpr (A.hit_time prev.2.1),prev.2.1⟩
  simpa only [A.cellsOn_length] using A.switchSites_nodup.length_le_of_subset sub

#print axioms cost_le_switches
#print axioms switches_le_cost
end
end DequeTraversal.Trace
