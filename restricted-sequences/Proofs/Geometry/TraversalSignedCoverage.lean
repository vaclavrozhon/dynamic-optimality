import Geometry.TraversalSignedTurns

/-! Every physical choice on a signed ray is purchased either by the
finite height telescope, by an endpoint, or by an actual nongrowing
site in the old or successor column. -/
namespace DequeTraversal.Trace
open Classical DequeSignedRows
noncomputable section
variable {n : Nat} (A : Trace n)

def heightCap := DequeGrid.total (List.range n) A.growthHeight

def cutEdge (j : Nat) (e : Site×Site) := (cutLevel j e.1,cutLevel j e.2)

def positiveMass (cap : Nat) (e : Site×Site) :=
  total (List.range cap) (fun i=>positive (cutEdge (i+1) e))

private theorem nonnegative_sum {α : Type} (xs : List α) (f : α→Int) (nn : ∀x∈xs,0≤f x) :
    0≤total xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have tail:=ih (fun a m=>nn a (List.mem_cons_of_mem _ m))
    have cur:=nn x List.mem_cons_self
    change 0≤f x+total xs f;omega

private theorem sum_covers {α : Type} {x : α} (xs : List α) (f : α→Int) (nn : ∀y∈xs,0≤f y)
    (m:x∈xs) : f x≤total xs f := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    have nna:=nn a List.mem_cons_self
    have nnt:=(fun y my=>nn y (List.mem_cons_of_mem _ my))
    change f x≤f a+total xs f
    rcases List.mem_cons.mp m with rfl|inTail
    · have tail:=nonnegative_sum xs f nnt;omega
    · have tail:=ih nnt inTail;omega

theorem positiveMass_nonneg (cap : Nat) (e : Site×Site) : 0≤positiveMass cap e :=
  nonnegative_sum _ _ (fun _ _=>Int.le_max_right ..)

theorem positiveMass_unit {cap j : Nat} {e : Site×Site} (pos : 0<j) (limit : j≤cap)
    (weight : 1≤positive (cutEdge j e)) : 1≤positiveMass cap e := by
  have eq : j-1+1=j:=by omega
  have val:=sum_covers (List.range cap) (fun i=>positive (cutEdge (i+1) e))
    (fun _ _=>Int.le_max_right ..) (List.mem_range.mpr (show j-1<cap by omega))
  rw [eq] at val;exact Int.le_trans weight val

def OldBad (t y : Nat) : Prop := ¬A.Grows A.growthHeight t y
def NextBad (t y : Nat) : Prop := ∀u,A.laterDate t y=some u→A.OldBad u y

def localTrouble (t : Nat) (s : Site) : Int :=
  if s.rank=0 then 2 else 2*(eventBit (A.OldBad t (s.rank-1))+eventBit (A.NextBad t (s.rank-1)))

theorem trouble_nonneg (t : Nat) (s : Site) : 0≤A.localTrouble t s := by
  unfold localTrouble;split
  · decide
  · have a:=event_nonneg (A.OldBad t (s.rank-1));have b:=event_nonneg (A.NextBad t (s.rank-1));omega

private theorem troubled {t y : Nat} (bad : A.OldBad t y ∨ A.NextBad t y) :
    2≤A.localTrouble t (A.raySite A.growthHeight t y) := by
  have old:=event_nonneg (A.OldBad t y);have new':=event_nonneg (A.NextBad t y)
  rcases bad with h|h <;> simp [localTrouble,raySite,eventBit,h] at ⊢ old new' <;> omega

private theorem nextGood {t y : Nat} (g : ¬ A.NextBad t y) :
    ∃u,A.laterDate t y=some u ∧ A.Grows A.growthHeight u y := by
  cases h:A.laterDate t y with
  | none => exact False.elim (g (fun u eq=>by simp [h] at eq))
  | some u =>
    by_cases good:A.Grows A.growthHeight u y
    · exact ⟨u,rfl,good⟩
    · apply False.elim;apply g
      intro v eq;rw [h] at eq;cases eq;exact good

private theorem level_limit {t y j : Nat} (cell:A.RayCell t y)
    (hi:j≤A.nextWeight A.growthHeight t y) : j≤A.heightCap := by
  have pop:=DequeGrid.Grid.any_le_sum (List.range n) A.growthHeight (List.mem_range.mpr (A.hit_live cell.1).1)
  cases next:A.laterDate t y with
  | none => simp [nextWeight,next] at hi;omega
  | some u =>
    have oo : j≤A.growthHeight y:=(Nat.le_min.mp (by simpa [nextWeight,next,oldWeight] using hi)).2
    exact Nat.le_trans oo pop

def ownedEdge (e : Site×Site) := ordinary e+2*inwardCount e

private theorem signed_point_cost {d : Bool} {t a b : Nat}
    (ij:Consecutive (A.trueRay d t) a b) :
    let f:=A.raySite A.growthHeight t
    ownedEdge (f a,f b)-positiveMass A.heightCap (f a,f b)≤A.localTrouble t (f a)+A.localTrouble t (f b) := by
  let f:=A.raySite A.growthHeight t
  let e:=(f a,f b)
  change ownedEdge e-positiveMass A.heightCap e≤A.localTrouble t (f a)+A.localTrouble t (f b)
  have aa:=(A.rayCell_spec (A.mem_trueRay.mp ij.first)).1
  have bb:=(A.rayCell_spec (A.mem_trueRay.mp ij.second)).1
  have adj:=A.real_adjacent ij.lt ij.first ij.second (fun z az zb mem=>ij.noMiddle z mem az zb)
  have nn:=positiveMass_nonneg A.heightCap e
  have l:=A.trouble_nonneg t (f a)
  have r:=A.trouble_nonneg t (f b)
  have price : ownedEdge e≤2 := by
    cases da:A.facesRight t a <;> cases db:A.facesRight t b <;> simp [e,f,ownedEdge,ordinary,inwardCount,falling,raySite,da,db]
  by_cases ea:A.OldBad t a ∨ A.NextBad t a
  · have pay:=A.troubled ea;change 2≤A.localTrouble t (f a) at pay;omega
  by_cases eb:A.OldBad t b ∨ A.NextBad t b
  · have pay:=A.troubled eb;change 2≤A.localTrouble t (f b) at pay;omega
  have ga:A.Grows A.growthHeight t a := Classical.byContradiction (fun h=>ea (Or.inl h))
  have gb:A.Grows A.growthHeight t b := Classical.byContradiction (fun h=>eb (Or.inl h))
  obtain ⟨u,au,ua⟩:=A.nextGood (fun bad=>ea (Or.inr bad))
  obtain ⟨v,bv,vb⟩:=A.nextGood (fun bad=>eb (Or.inr bad))
  cases da:A.facesRight t a <;> cases db:A.facesRight t b
  case false.false =>
    have sponsor:=A.left_on_return adj bb bv db
    obtain ⟨j,pos,hi,lo⟩:=A.growing_receipt bv sponsor ga vb
    have value:=positiveMass_unit pos (A.level_limit bb hi) (e:=e) (by
      simp [positive,cutEdge,cutLevel,residual,e,f,raySite,da,db,hi,Nat.not_le_of_lt lo] <;> decide)
    have unit : ownedEdge e=1:=by simp [e,f,ownedEdge,ordinary,inwardCount,falling,raySite,da,db]
    omega
  case false.true =>
    have none : ownedEdge e=0:=by simp [e,f,ownedEdge,ordinary,inwardCount,falling,raySite,da,db]
    omega
  case true.false =>
    have sa:=A.right_on_return adj aa au da
    have sb:=A.left_on_return adj bb bv db
    unfold Grows at ua vb;rw [sa] at ua;rw [sb] at vb;omega
  case true.true =>
    have sponsor:=A.right_on_return adj aa au da
    obtain ⟨j,pos,hi,lo⟩:=A.growing_receipt au sponsor gb ua
    have value:=positiveMass_unit pos (A.level_limit aa hi) (e:=e) (by
      simp [positive,cutEdge,cutLevel,residual,e,f,raySite,da,db,hi,Nat.not_le_of_lt lo] <;> decide)
    have unit : ownedEdge e=1:=by simp [e,f,ownedEdge,ordinary,inwardCount,falling,raySite,da,db]
    omega

private theorem cap_on_edge (e: Site×Site) : ownedEdge e≤2 := by
  obtain ⟨a,b⟩:=e
  cases da:a.rightward <;> cases db:b.rightward <;> simp [ownedEdge,ordinary,inwardCount,falling,da,db]

theorem one_real_ray (d : Bool) (t : Nat) :
    ((A.trueRay d t).length:Int) ≤ 4+
    total (A.trueRay d t) (fun y=>4*(eventBit (A.OldBad t y)+eventBit (A.NextBad t y)))+
    total (edges leftEnd rightEnd (A.signedRay A.growthHeight d t)) (positiveMass A.heightCap) := by
  let run:=A.signedRay A.growthHeight d t
  have edgesB:=pointwise_edges (A.raySite A.growthHeight t) leftEnd rightEnd (A.trueRay_order d t)
    (fun e=>ownedEdge e-positiveMass A.heightCap e) (A.localTrouble t) (A.localTrouble t) (by
      intro s
      have own:=cap_on_edge (leftEnd,s);have nn:=positiveMass_nonneg A.heightCap (leftEnd,s)
      have sp:=A.trouble_nonneg t s
      have ep:A.localTrouble t leftEnd=2:=by simp [localTrouble,leftEnd]
      omega) (by
      intro s
      have own:=cap_on_edge (s,rightEnd);have nn:=positiveMass_nonneg A.heightCap (s,rightEnd)
      have sp:=A.trouble_nonneg t s
      have ep:A.localTrouble t rightEnd=2:=by simp [localTrouble,rightEnd]
      omega) (fun _ _ ij=>A.signed_point_cost ij)
  have sites:=owned_sites run
  have asSum: ownedEdge=(fun e=>ordinary e+(inwardCount e+inwardCount e)) := by
    funext e;unfold ownedEdge;omega
  rw [sum_sub,asSum,sum_add,sum_add] at edgesB
  have fee: total run (fun s=>A.localTrouble t s+A.localTrouble t s)=
      total (A.trueRay d t) (fun y=>4*(eventBit (A.OldBad t y)+eventBit (A.NextBad t y))) := by
    unfold run signedRay total;rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _;simp [localTrouble,raySite];omega
  have len:(run.length:Int)=((A.trueRay d t).length:Int):=by simp [run,signedRay]
  change _≤A.localTrouble t leftEnd+total run _+A.localTrouble t rightEnd at edgesB
  change total (edges leftEnd rightEnd run) ordinary+
    (total (edges leftEnd rightEnd run) inwardCount+total (edges leftEnd rightEnd run) inwardCount)-
    total (edges leftEnd rightEnd run) (positiveMass A.heightCap)≤_ at edgesB
  rw [fee,←sites,len] at edgesB
  have l:A.localTrouble t leftEnd=2:=by simp [localTrouble,leftEnd]
  have r:A.localTrouble t rightEnd=2:=by simp [localTrouble,rightEnd]
  change _≤4+_+total (edges leftEnd rightEnd run) _
  omega

theorem bad_mass (d : Bool) :
    (A.markedRay d A.OldBad (List.range n)).length≤growthConstant*(2*n+3*DequeGrid.total (List.range n) A.growthWeight) := by
  let L:=A.markedRay d A.OldBad (List.range n)
  apply A.all_nongrowing L (A.markedRay_nodup _ _ List.nodup_range)
  · exact fun e m=>(A.mem_markedRay.mp m).2.1
  · intro e m
    obtain ⟨_,ray,small⟩:=A.mem_markedRay.mp m
    have side:=(A.rayCell_spec ray).2
    unfold OldBad Grows at small
    rw [side] at small;exact Nat.le_of_not_gt small

/-- Successor exceptions inject into a final target or a unique later
nongrowing mark, whose original side may be different from this ray. -/
theorem next_bad_mass (d : Bool) :
    (A.markedRay d A.NextBad (List.range n)).length≤n+
    (A.markedRay false A.OldBad (List.range n)).length+(A.markedRay true A.OldBad (List.range n)).length := by
  let L:=A.markedRay d A.NextBad (List.range n)
  let dest (e:Nat×Nat):Sum Nat (Nat×Nat):=
    match A.laterDate e.1 e.2 with
    | none => Sum.inl e.2
    | some v => Sum.inr (v,e.2)
  have site (e : Nat×Nat) (m:e∈L) := (A.mem_markedRay.mp m).2
  have unique {e f : Nat×Nat} (em:e∈L) (fm:f∈L) (eq:dest e=dest f) : e=f := by
    have ef:=(A.rayCell_spec (site e em).1).1
    have ff:=(A.rayCell_spec (site f fm).1).1
    cases u:A.laterDate e.1 e.2 <;> cases v:A.laterDate f.1 f.2 <;> simp [dest,u,v] at eq
    case none.none =>
      have en:=A.later_none.mp u;have fn':=A.later_none.mp v
      rw [eq] at ef en
      rcases Nat.lt_trichotomy e.1 f.1 with lt|same|gt
      · exact False.elim (en _ lt ff)
      · exact Prod.ext same eq
      · exact False.elim (fn' _ gt ef)
    case some.some s t =>
      have ep:=((A.later_some ef).mp u).1
      have fp:=((A.later_some ff).mp v).1
      rw [eq.1,eq.2] at ep
      exact Prod.ext (A.previous_unique ep fp) eq.2
  let old:=A.markedRay false A.OldBad (List.range n)++A.markedRay true A.OldBad (List.range n)
  let tickets:List (Sum Nat (Nat×Nat)):=(List.range n).map Sum.inl++old.map Sum.inr
  have sub:L.map dest⊆tickets := by
    intro q mq
    obtain ⟨e,em,rfl⟩:=List.mem_map.mp mq
    obtain ⟨ray,ng⟩:=site e em
    have ec:=(A.rayCell_spec ray).1
    cases next:A.laterDate e.1 e.2 with
    | none =>
      apply List.mem_append_left
      simpa [dest,next] using (List.mem_map_of_mem (f:=Sum.inl (β:=Nat×Nat)) (List.mem_range.mpr (A.hit_live ec.1).1))
    | some v =>
      obtain ⟨_,vc⟩:=(A.later_some ec).mp next
      apply List.mem_append_right
      simp only [dest,next,List.mem_map]
      refine ⟨(v,e.2),?_,rfl⟩
      have hit:=A.rayCell_side vc
      have valid:=List.mem_range.mpr (A.hit_time vc.1)
      have bad:=ng v next
      cases side:A.actualSide v e.2 with
      | false => apply List.mem_append_left;exact A.mem_markedRay.mpr ⟨valid,side ▸ hit,bad⟩
      | true => apply List.mem_append_right;exact A.mem_markedRay.mpr ⟨valid,side ▸ hit,bad⟩
  have nd:(L.map dest).Nodup:=List.pairwise_map.mpr
    ((A.markedRay_nodup _ _ List.nodup_range).imp_of_mem (fun em fm ne eq=>ne (unique em fm eq)))
  have cap:=nd.length_le_of_subset sub
  simpa [tickets,old,L,Nat.add_assoc] using cap

end
end DequeTraversal.Trace
