import Geometry.LookCompiler
import Geometry.GeneralLinear
import Geometry.LookEpochs

/-! Nondeleting endpoint searches cost linear total work together with genuine
deque updates. The comparison calls the pure-update theorem on an explicitly
constructed ordinary history, including the two guard pops for each admission. -/
namespace DequeLooks

private def startBlocks (d : Int) : List Int → List Nat → List Block
  | x::xs,q::qs => ⟨x,d,q⟩::startBlocks d xs qs
  | _,_ => []

private theorem start_spec (d : Int) (xs : List Int) (qs : List Nat) (len : qs.length=xs.length)
    (cold : ∀x∈xs,d<x) :
    vals (startBlocks d xs qs)=xs ∧ quotas (startBlocks d xs qs)=qs ∧
    Good (startBlocks d xs qs) ∧ ∀b∈startBlocks d xs qs,b.low=d := by
  induction xs generalizing qs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨rfl,rfl,trivial,by simp [startBlocks]⟩
  | cons x xs ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      obtain ⟨v,qu,g,all⟩ := ih qs (by simpa using len) (fun z m=>cold z (List.mem_cons_of_mem _ m))
      have lo := cold x List.mem_cons_self
      refine ⟨congrArg (List.cons x) v,congrArg (List.cons q) qu,⟨lo,?_,g⟩,?_⟩
      · intro b m; exact (all b m) ▸ lo
      · intro b m
        rcases List.mem_cons.mp m with rfl | old
        · rfl
        · exact all _ old

private def floorHeight : List Int → Int
  | [] => 0
  | x::xs => min x (floorHeight xs)

private theorem floor_le (xs : List Int) : ∀x∈xs,floorHeight xs≤x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro z mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact Int.min_le_left .. 
    · exact Int.le_trans (Int.min_le_right ..) (ih _ m)

private theorem front_length (bs : List Block) :
    (front bs).length=(vals bs).length+(quotas bs).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [front,vals,quotas] at ih ⊢; omega

private theorem layout_length (l r : List Block) :
    (layout l r).length=(reals l r).length+mass l r := by
  simp [layout,reals,front_length,mass]; omega

def lookCoefficient : Nat := 3*DequeGeometry.dequeCoefficient

theorem look_local : LocalBound lookCoefficient := by
  intro xs p good _large short
  let k := p.length+5
  let data := scaled k xs
  let w := scaleProgram k p
  let m := xs.length/2
  let a := data.take m
  let b := (data.drop m).reverse
  have size : data.length=xs.length := by simp [data,scaled]
  have wordlen : w.length=p.length := by simp [w,scaleProgram]
  have rightSize : b.length=xs.length-m := by simp [b,size]
  have leftSize : a.length=m := by simp [a,size,Nat.min_eq_left (show m≤xs.length by dsimp [m]; omega)]
  have na : w.length≤a.length := by rw [wordlen,leftSize]; dsimp [m]; omega
  have nb : w.length≤b.length := by rw [wordlen,rightSize]; dsimp [m]; omega
  obtain ⟨qa,qb,la,lb,prescription⟩ := reserve (w.map Prod.snd) a.length b.length (by simpa using na) (by simpa using nb)
  let d := floorHeight data-1
  have cold : ∀x∈data,d<x := fun x m=>by have := floor_le data x m; dsimp [d]; omega
  have ac : ∀x∈a,d<x := fun x mem=>cold _ (List.mem_of_mem_take mem)
  have bc : ∀x∈b,d<x := fun x mem=>cold _ (List.mem_of_mem_drop (List.mem_reverse.mp mem))
  let l := startBlocks d a qa
  let r := startBlocks d b qb
  obtain ⟨lv,lq,lg,_⟩ := start_spec d a qa la ac
  obtain ⟨rv,rq,rg,_⟩ := start_spec d b qb lb bc
  have same : reals l r=data := by simp [reals,l,r,lv,rv,a,b]
  have pos : 0<(k:Int) := by dsimp [k]; omega
  have room : Room k (reals l r) w := same ▸ scale_room pos xs p good
  have plan : Plan (quotas l) (quotas r) (w.map Prod.snd) := by
    simpa only [l,r,lq,rq] using prescription
  obtain ⟨raw,fr,ok,fee,cap⟩ := compilePhase w l r k (by simp [wordlen,k]) lg rg room plan
  have pure := DequeGeometry.deque_height_cost (layout l r) raw fr ok
  have initial := layout_length l r
  rw [same,size] at initial
  rw [same] at fee
  change Cost (scaled k xs) (scaleProgram k p)≤_ at fee
  rw [scale_cost pos] at fee
  rw [wordlen] at cap
  have count : (layout l r).length+raw.length ≤ 3*xs.length := by omega
  have bound := Nat.mul_le_mul_left DequeGeometry.dequeCoefficient count
  have eq : DequeGeometry.dequeCoefficient*(3*xs.length)=lookCoefficient*xs.length := by
    unfold lookCoefficient; ac_rfl
  exact Nat.le_trans fee (Nat.le_trans pure (eq ▸ bound))

/-- Completely arbitrary initial profiles, including ties, and any legal
mixed sequence. Only the dictionary size and the number of genuine queries
and updates occur on the right-hand side. -/
theorem endpoint_look_cost (xs : List Int) (p : Program) (ok : Valid xs p) :
    Cost xs p≤lookCoefficient*xs.length+(9*lookCoefficient+8)*p.length :=
  arbitrary_cost look_local xs p ok

end DequeLooks
