import Geometry.TraversalActivityTariff
import Audits.GridTelescope

/-! Sum the physical target bins with a constant independent of the largest
activity, including the zero-th dyadic level. -/
namespace DequeTraversal.Trace
open Classical DequeTraversalCorner DequeGrid
open DequeGrid.Grid (logHeight rank_le capped_fee times_sum)
noncomputable section
variable {n : Nat} (A : Trace n)

def highAt (n : Nat) (F : Nat→Nat) (j : Nat) := (List.range n).filter fun y=>decide (j≤logHeight F y)
def sliceAt (n : Nat) (F : Nat→Nat) (j : Nat) := (List.range n).filter fun y=>decide (j=logHeight F y)

theorem highAt_budget (n cap : Nat) (F : Nat→Nat) :
    total (List.range cap) (fun i=>(2^(i+1)+1)*(highAt n F (i+1)).length) ≤
      3*total (List.range n) F := by
  have row (t : Nat) : (2^t+1)*(highAt n F t).length =
      total (List.range n) (fun p=>if t≤logHeight F p then 2^t+1 else 0) := by
    unfold highAt
    rw [Grid.count_yes]
    change (2^t+1)*total (List.range n) (fun x=>if decide (t≤logHeight F x) then 1 else 0)=_
    rw [←times_sum]
    apply eq_sum; intro p _; by_cases yes : t≤logHeight F p <;> simp [yes]
  rw [eq_sum _ _ _ (fun i _=>row (i+1)),swap_sum]
  calc _≤total (List.range n) (fun p=>3*F p) :=
          le_sum _ _ _ (fun p _=>capped_fee cap F p)
       _=_ := times_sum _ _ _

def growthWeight (A : Trace n) (y : Nat) := (A.switchInto true y).length+(A.switchInto false y).length

private theorem grows_above (d : Bool) (y : Nat) :
    (A.switchInto d y).length≤A.growthWeight y := by cases d <;> simp [growthWeight]

private theorem target_bill_le {D : List Nat} {d : Bool} {K : Nat}
    (b : ∀ y∈D,(A.switchInto d y).length≤K) : A.changeBudget d D≤K*D.length := by
  induction D with
  | nil => simp [changeBudget]
  | cons y ys ih =>
    have bys:=ih (fun w m=>b w (by simp [m]))
    have by0:=b y (by simp)
    simp only [changeBudget,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

def growthConstant := 48*rectangleCoefficient+16

/-- The actual cost in the j-th target bin with nongrowing assigned sponsorship. -/
theorem actual_bin_growth {d : Bool} (raw : List (Nat×Nat)) (nd : raw.Nodup)
    (ray : ∀e∈raw,A.RayHit d e.1 e.2) (j : Nat)
    (same : ∀e∈raw,logHeight A.growthWeight e.2=j)
    (large : ∀e∈raw,j≤logHeight A.growthWeight (A.sponsor d e.1 e.2)) :
    raw.length≤growthConstant*((2^j+1)*(highAt n A.growthWeight j).length) := by
  let D:=sliceAt n A.growthWeight j
  let H:=highAt n A.growthWeight j
  have sub : D⊆H := by
    intro y hy
    obtain ⟨rn,eq⟩:=List.mem_filter.mp hy
    exact List.mem_filter.mpr ⟨rn,decide_eq_true (Nat.le_of_eq (of_decide_eq_true eq))⟩
  have dn : D.Nodup := List.nodup_range.filter _
  have sd : D.length≤H.length := dn.length_le_of_subset sub
  have hn : H.Nodup:=List.nodup_range.filter _
  have within : ∀y∈H,y<n := fun y m=>List.mem_range.mp (List.mem_filter.mp m).1
  have tgt : ∀e∈raw,e.2∈D := fun e h=>List.mem_filter.mpr
    ⟨List.mem_range.mpr (A.hit_live (ray e h).1).1,decide_eq_true (same e h).symm⟩
  have owner {t y : Nat} (hit : A.RayHit d t y) : A.sponsor d t y<n := by
    cases d with
    | true => exact Nat.lt_of_le_of_lt (A.leftSponsor_le t y) (A.src_bound t hit.1.1)
    | false =>
      have bound:=A.mirror.src_bound t hit.1.1
      exact rev_lt (Nat.lt_of_le_of_lt (A.mirror.leftSponsor_le _ _) bound)
  have members : ∀e∈raw,A.sponsor d e.1 e.2∈H := fun e h=>List.mem_filter.mpr
    ⟨List.mem_range.mpr (owner (ray e h)),decide_eq_true (large e h)⟩
  have low : ∀y∈D,(A.switchInto d y).length≤2^(j+1) := by
    intro y m
    have eq : j=logHeight A.growthWeight y := of_decide_eq_true (List.mem_filter.mp m).2
    have bound:=Grid.less_activity (F:=A.growthWeight) (z:=y) (t:=j+1) (by omega)
    exact Nat.le_trans (A.grows_above d y) (Nat.le_of_lt bound)
  have h:=A.sponsored_target_bin nd hn within sub ray tgt members (fun e m=>low _ (tgt e m))
  have budget:=A.target_bill_le low
  let U := (2^j+1)*H.length
  have up : H.length≤U := by
    change H.length≤(2^j+1)*H.length
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have k : 2^(j+1)+1≤2*(2^j+1) := by rw [Nat.pow_succ]; omega
  have ct : A.changeBudget d D≤2*U := by
    calc _ ≤ 2^(j+1)*D.length := budget
         _ ≤ (2*(2^j+1))*H.length := Nat.mul_le_mul (by omega) sd
         _ = 2*U := Nat.mul_assoc _ _ _
  have shuffle (a b c f g : Nat) : c*((a*f)*(b*g))=((a*b)*c)*(f*g) := by ac_rfl
  have largeFee : rectangleCoefficient*((2^(j+1)+1)*(24*H.length))≤(48*rectangleCoefficient)*U := by
    calc _ ≤ rectangleCoefficient*((2*(2^j+1))*(24*H.length)) :=
             Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ k)
         _ = ((2*24)*rectangleCoefficient)*U := shuffle 2 24 _ _ _
         _ = _ := rfl
  change raw.length≤(48*rectangleCoefficient+16)*U
  rw [Nat.add_mul]
  omega

private theorem one_bucket (cap a : Nat) (small : a<cap) :
    total (List.range cap) (fun j=>if a=j then 1 else 0)=1 := by
  have h:=mask_sum (xs:=[a]) (ys:=List.range cap) (by simp) List.nodup_range
    (by simpa using small) (fun _=>1)
  simpa [total,eq_comm] using h.symm

private theorem bucket_count {α : Type} (xs : List α) (key : α→Nat) (cap : Nat)
    (small : ∀e∈xs,key e<cap) :
    xs.length=total (List.range cap) (fun j=>(xs.filter fun e=>decide (key e=j)).length) := by
  induction xs with
  | nil => simp [const_sum]
  | cons e xs ih =>
    have tail:=ih (fun x mx=>small x (by simp [mx]))
    have one:=one_bucket cap (key e) (small e (by simp))
    have row (j : Nat) :
        ((e::xs).filter fun z=>decide (key z=j)).length =
          (if key e=j then 1 else 0)+(xs.filter fun z=>decide (key z=j)).length := by
      by_cases hit : key e=j <;> simp [hit]; omega
    rw [eq_sum _ _ _ (fun j _=>row j),add_sum,one,←tail]
    simp [Nat.add_comm]

theorem all_high_budget (n cap : Nat) (F : Nat→Nat) :
    total (List.range (cap+1)) (fun j=>(2^j+1)*(highAt n F j).length) ≤
      2*n+3*total (List.range n) F := by
  have h:=highAt_budget n cap F
  rw [List.range_succ_eq_map]
  simp only [total,List.map_cons,List.sum_cons,List.map_map] at h ⊢
  have zeroBin : highAt n F 0=List.range n := List.filter_eq_self.mpr (by simp)
  rw [zeroBin,List.length_range]
  exact Nat.add_le_add_left h (2*n)

/-- Genuine cells with nongrowing assigned sponsors have linear total count
in the dictionary size plus true changes of source direction. -/
theorem all_nongrowing {d : Bool} (raw : List (Nat×Nat)) (nd : raw.Nodup)
    (ray : ∀e∈raw,A.RayHit d e.1 e.2)
    (large : ∀e∈raw,logHeight A.growthWeight e.2≤logHeight A.growthWeight (A.sponsor d e.1 e.2)) :
    raw.length≤growthConstant*(2*n+3*total (List.range n) A.growthWeight) := by
  let cap:=total (List.range n) A.growthWeight
  let key (e : Nat×Nat):= logHeight A.growthWeight e.2
  let bin (j : Nat):=raw.filter (fun e=>decide (key e=j))
  have bound : ∀e∈raw,key e<cap+1 := by
    intro e he
    have mem:=List.mem_range.mpr (A.hit_live (ray e he).1).1
    have budget:=Grid.any_le_sum (List.range n) A.growthWeight mem
    have depth:=rank_le A.growthWeight e.2
    dsimp [cap,key]; omega
  have price (j : Nat) : (bin j).length≤growthConstant*((2^j+1)*(highAt n A.growthWeight j).length) := by
    apply A.actual_bin_growth (bin j) (nd.filter _) (fun e he=>ray e (List.mem_filter.mp he).1) j
    · intro e he;exact of_decide_eq_true (List.mem_filter.mp he).2
    · intro e he
      obtain ⟨old,test⟩:=List.mem_filter.mp he
      have same : key e=j:=of_decide_eq_true test
      exact same ▸ large e old
  calc raw.length = total (List.range (cap+1)) (fun j=>(bin j).length) := bucket_count raw key _ bound
       _ ≤ total (List.range (cap+1)) (fun j=>growthConstant*((2^j+1)*(highAt n A.growthWeight j).length)) :=
             le_sum _ _ _ (fun j _=>price j)
       _ = _ := times_sum _ _ _
       _ ≤ _ := Nat.mul_le_mul_left _ (all_high_budget n cap A.growthWeight)

/-- The summed per-target activity is exactly the cardinality of the physical
switch list in the two-change budget. It counts each changed contact once. -/
theorem growthWeight_eq_switchSites :
    total (List.range n) A.growthWeight=A.switchSites.length := by
  let selected (y : Nat):=A.switchSites.filter (fun e=>decide (e.2=y))
  have cover : ∀e∈A.switchSites,e.2<n := by
    intro e m
    obtain ⟨t,pr,_⟩:=(A.mem_switchSites e).mp m
    exact (A.hit_live pr.2.1).1
  have per (y : Nat) : (selected y).length=A.growthWeight y := by
    let points:=(selected y).map Prod.fst
    have exactSite {t : Nat} : t∈points ↔ A.Changed t y := by
      constructor
      · intro h
        obtain ⟨⟨s,z⟩,mem,eq⟩:=List.mem_map.mp h
        obtain ⟨p,yy⟩:=List.mem_filter.mp mem
        have eqy : z=y:=of_decide_eq_true yy
        change s=t at eq
        subst s;subst z
        exact (A.mem_switchSites _).mp p
      · intro changed
        apply List.mem_map.mpr
        exact ⟨(t,y),List.mem_filter.mpr ⟨(A.mem_switchSites _).mpr changed,by simp⟩,rfl⟩
    have nd : points.Nodup := List.pairwise_map.mpr
      ((A.switchSites_nodup.filter _).imp_of_mem (by
        intro p q hp hq diff eq
        have py : p.2=y:=of_decide_eq_true (List.mem_filter.mp hp).2
        have qy : q.2=y:=of_decide_eq_true (List.mem_filter.mp hq).2
        exact diff (Prod.ext eq (py.trans qy.symm))))
    have sep : ∀t∈A.switchInto true y,∀s∈A.switchInto false y,t≠s := by
      intro t ht s hs eq
      subst s
      have a:=(A.switchInto_mem.mp ht).2.2
      have b:=(A.switchInto_mem.mp hs).2.2
      simp [rayRank] at a b;omega
    have ndDates : (A.switchInto true y++A.switchInto false y).Nodup :=
      List.pairwise_append.mpr ⟨List.nodup_range.filter _,List.nodup_range.filter _,sep⟩
    have eq:=List.perm_ext_iff_of_nodup nd ndDates
    have perm := eq.mpr (by
      intro t
      rw [exactSite,List.mem_append,A.switchInto_mem,A.switchInto_mem]
      constructor
      · intro c
        obtain ⟨s,previous,dir⟩:= (show A.Changed t y from c)
        rcases dir with ⟨_,hy⟩|⟨hy,_⟩
        · exact Or.inr ⟨c,previous.2.1,by simpa [rayRank] using hy⟩
        · exact Or.inl ⟨c,previous.2.1,by simpa [rayRank] using hy⟩
      · rintro (h|h) <;> exact h.1)
    simpa [points,growthWeight] using perm.length_eq
  calc _=total (List.range n) (fun y=>(selected y).length) :=
          eq_sum _ _ _ (fun y _=>(per y).symm)
       _=_ := (bucket_count A.switchSites Prod.snd n cover).symm

end
end DequeTraversal.Trace
