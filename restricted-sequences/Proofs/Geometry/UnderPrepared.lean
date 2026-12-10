import Geometry.UnderAbsolute
import Geometry.ArmPreparation
import Geometry.UnderLinear

/-! Removing the empty-start convention from the static receiving-arm bound.
The actual under-threshold masks are matched row by row, including old ties,
and the prepared word contains no push after a deletion. -/
namespace DequeUnderAbs
open DequeUnder DequeEquiv DequeUnderEquiv DequeHeights

private theorem paid_word (w : List Command) (balance : Balanced 0 w) (order : StaticOrder w) :
    wordCost 0 [] w≤(Arm.scanCoefficient+1)*w.length := by
  obtain ⟨A,start,ended,code⟩ := has_arm balance order
  have complete (x : Nat) (real : A.birth x<x) : x<w.length := by
    by_cases h:x<w.length
    · exact h
    · have m := A.inventory.mpr (show A.Live x x from ⟨real,Nat.le_refl _⟩)
      simp [ended x (by omega)] at m
  have volume := A.touches_linear w.length complete
  have run := A.cost_run 0 w (by simpa using code)
  have empty : A.profile 0=[] := by simp [Arm.profile,start]
  simp only [empty,Nat.zero_add] at run
  rw [Nat.add_mul,Nat.one_mul]; omega

private theorem count_by_rank {xs ys : List Int} {s t : Int} (size : xs.length=ys.length)
    (bits : ∀i,i<xs.length→(atHeight xs i=s ↔ atHeight ys i=t)) : xs.count s=ys.count t := by
  induction xs generalizing ys with
  | nil =>
    have eq : ys=[] := List.length_eq_zero_iff.mp size.symm
    simp [eq]
  | cons a as ih =>
    cases ys with
    | nil => simp at size
    | cons b bs =>
      have sizes : as.length=bs.length := by simpa using size
      have heads := bits 0 (by simp)
      simp only [height_head] at heads
      have tail := ih sizes (fun i hi=>by simpa using bits (i+1) (by simpa using hi))
      by_cases on : a=s
      · have eq := heads.mp on; simp [on,eq,tail]
      · have off : b≠t := fun h=>on (heads.mpr h)
        simp [on,off,tail]

private theorem preserved_fresh (c : Command) (ys : List Int) (u : Nat) (f : Fresh u ys) :
    Fresh (u+1) (c.step u ys) := by
  intro i hi
  cases c with
  | idle =>
    change atHeight ys i < _
    have := f i hi; omega
  | push =>
    change atHeight ((u:Int)::ys) i<_
    cases i with
    | zero => simp; omega
    | succ i =>
      have lt : i<ys.length := by simpa [Command.step] using hi
      have := f i lt
      simp only [height_cons]; omega
  | near cut =>
    change atHeight (scanFrom u (min cut (ys.headD 0)) ys.tail) i<_
    have lt : i<ys.tail.length := by simpa [Command.step] using hi
    rw [scanFrom_at _ _ _ _ lt]
    split <;> have := fresh_tail f i lt <;> omega
  | far cut =>
    change atHeight (scanFar u cut ys) i<_
    have lt : i<ys.length := by change i<(scanFar u cut ys).length at hi; simpa using hi
    rw [scanFar_at _ _ _ _ lt]
    split <;> have := f _ lt <;> omega

private structure RowProof (s : Int) (c : Command) (xs : List Int)
    (u : Nat) (d : Command) (ys : List Int) : Prop where
  next : Profiles (step s c xs) (d.step u ys)
  cost : price s c xs=d.cost u ys
  shrinks : (d.step u ys).length≤ys.length
  noPush : d≠.push
  balance : ∀w, Balanced (d.step u ys).length w → Balanced ys.length (d::w)

private theorem replayRow {s : Int} {u : Nat} {xs ys : List Int} (c : Command)
    (eq : Profiles xs ys) (sf : Fresh s xs) (uf : Fresh u ys)
    (valid : ∀ k,c=.near k→xs≠[]) (noPush : c≠.push) : ∃d,RowProof s c xs u d ys := by
  cases c with
  | idle => exact ⟨.idle,eq,rfl,Nat.le_refl _,(by intro h; cases h),fun _ h=>.idle h⟩
  | push => contradiction
  | near k =>
    cases xs with
    | nil => exact False.elim (valid k rfl rfl)
    | cons a xs =>
      cases ys with
      | nil => have := eq.1; simp at this
      | cons b ys =>
        obtain ⟨cut,cap,masks,matching⟩ := profiles_deletion eq sf uf k
        refine ⟨.near cut,?_,?_,?_,(by intro h; cases h),?_⟩
        · simpa [step,Command.step,Int.min_eq_left cap] using matching
        · simp only [price,Command.cost,List.headD_cons,List.tail_cons,Int.min_eq_left cap,Nat.add_right_inj]
          have len : xs.length=ys.length := by have := eq.1; simpa using this
          apply count_by_rank (by simp [len])
          intro i live
          have il : i<xs.length := by simpa using live
          have fx : Fresh s xs := fresh_tail sf
          have fy : Fresh u ys := fresh_tail uf
          rw [fresh_scanFrom_at (xs:=xs) fx _ il, fresh_scanFrom_at (xs:=ys) fy _ (len ▸ il)]
          exact masks i il
        · simp [Command.step]
        · intro w h
          simp only [Command.step,List.tail_cons,scanFrom_length] at h
          exact DequeArm.Balanced.near h
  | far cut =>
    obtain ⟨b,marks,next⟩ := profiles_far eq sf uf cut
    refine ⟨.far b,next,?_,?_,(by intro h; cases h),?_⟩
    · change (scanFrom s cut xs.reverse).count s=(scanFrom u b ys.reverse).count (u:Int)
      rw [←List.count_reverse (l:=scanFrom s cut xs.reverse),←List.count_reverse (l:=scanFrom u b ys.reverse)]
      change (scanFar s cut xs).count s=(scanFar u b ys).count (u:Int)
      apply count_by_rank (by simp [eq.1])
      intro i hi
      have ix : i<xs.length := by simpa using hi
      rw [fresh_far_at sf cut ix,fresh_far_at uf b (eq.1 ▸ ix)]
      exact marks i ix
    · change (scanFar u b ys).length≤_; simp
    · intro w h
      change Balanced (scanFar u b ys).length w at h
      rw [scanFar_length] at h
      exact DequeArm.Balanced.far _ h

private def dropAll (d : Nat) := List.replicate d (Command.near (-1))

private theorem drain (d : Nat) : Balanced d (dropAll d) := by
  induction d with
  | zero => exact .done
  | succ d ih => simpa [dropAll,Balanced,Command.erase,List.replicate_succ] using DequeArm.Balanced.near ih

private theorem replay {xs ys : List Int} (eq : Profiles xs ys) (s : Nat) (p : Program)
    (fresh : Fresh s ys) (valid : Legal xs p) :
    ∃ w : List Command, ∃ d : Nat, w.length=p.length ∧ d≤ys.length ∧ Command.push∉w ∧
      Balanced ys.length (w++dropAll d) ∧ Cost xs p=wordCost s ys w := by
  induction p generalizing xs ys s with
  | nil => exact ⟨[],ys.length,rfl,Nat.le_refl _,by simp,drain _,rfl⟩
  | cons row p ih =>
    obtain ⟨v,c⟩ := row
    obtain ⟨f,nonempty,noPush,tail⟩ := valid
    obtain ⟨d,one⟩ := replayRow c eq f fresh nonempty noPush
    obtain ⟨w,k,len,remains,free,bal,fee⟩ := ih one.next (s+1) (preserved_fresh d ys s fresh) tail
    refine ⟨d::w,k,by simp [len],Nat.le_trans remains one.shrinks,?_,one.balance _ bal,?_⟩
    · simp [free,Ne.symm one.noPush]
    · simp only [Cost,wordCost,one.cost,fee]

private def prepareCommand : DequeArm.Command → Command
  | .idle => .idle
  | .push => .push
  | .near => .near (-1)
  | .far cut => .far cut

private theorem prepare_run (w : List DequeArm.Command) (u : Nat) (ys : List Int)
    (ok : ∀c∈w,DequeArmPrep.PrepOp c) :
    wordRun u ys (w.map prepareCommand)=DequeArm.wordRun u ys w := by
  induction w generalizing u ys with
  | nil => rfl
  | cons c w ih =>
    have allow := ok c List.mem_cons_self
    have follow := fun d hd=>ok d (List.mem_cons_of_mem _ hd)
    cases c with
    | near | idle => contradiction
    | far cut | push => simpa [DequeArm.wordRun,wordRun,prepareCommand,DequeArm.Command.step,Command.step] using ih (u+1) _ follow

private theorem prepare_balanced (w : List DequeArm.Command) (u : Nat) (ys : List Int)
    (ok : ∀c∈w,DequeArmPrep.PrepOp c) (tail : List Command)
    (chain : Balanced (DequeArm.wordRun u ys w).length tail) :
    Balanced ys.length (w.map prepareCommand++tail) := by
  induction w generalizing u ys with
  | nil => exact chain
  | cons c w ih =>
    have next := ih (u:=u+1) (ys:=c.step u ys) (fun d hd=>ok d (List.mem_cons_of_mem _ hd)) chain
    have allow := ok c List.mem_cons_self
    cases c with
    | near | idle => contradiction
    | push => exact DequeArm.Balanced.push next
    | far cut =>
      change Balanced (scanFar u cut ys).length _ at next
      rw [scanFar_length] at next
      exact DequeArm.Balanced.far _ next

private theorem static_join (w : List DequeArm.Command) (ok : ∀c∈w,DequeArmPrep.PrepOp c)
    (b : List Command) (noPush : Command.push∉b) :
    StaticOrder (w.map prepareCommand++b) := by
  let a := w.map prepareCommand
  change StaticOrder (a++b)
  intro i j hi hj k n p
  have after : a.length≤i := by
    by_cases old:i<a.length
    · rw [List.getElem_append_left old] at n
      obtain ⟨c,hc,e⟩ := List.mem_map.mp (List.getElem_mem old : a[i]∈a)
      have allowed := ok c hc
      rw [←e] at n
      cases c <;> simp_all [prepareCommand,DequeArmPrep.PrepOp]
    · omega
  have before : j<a.length := by
    by_cases v:j<a.length
    · exact v
    · rw [List.getElem_append_right (by omega : a.length≤j)] at p
      exact False.elim (noPush (p ▸ List.getElem_mem (by simp only [List.length_append] at hj; omega)))
  omega

/-- The true numerical static under-threshold deletion sequence, starting at an
arbitrary prescribed list with arbitrary ties and arbitrary fresh clocks.
Far probes can be interspersed with the deletions, including before the first. -/
theorem arbitrary_cost (xs : List Int) (p : Program) (valid : Legal xs p) :
    Cost xs p≤(Arm.scanCoefficient+1)*(4*xs.length+p.length) := by
  obtain ⟨w,allowed,short,eq,fresh⟩ := DequeArmPrep.preparation xs
  obtain ⟨body,d,len,remains,unique,bal,paid⟩ := replay eq w.length p fresh valid
  let start := w.map prepareCommand
  let rest := body++dropAll d
  have balance : Balanced 0 (start++rest) := prepare_balanced w 0 [] allowed rest bal
  have order : StaticOrder (start++rest) := static_join w allowed rest (by
    simp [rest,dropAll,unique])
  have fee := paid_word (start++rest) balance order
  have before : wordRun 0 [] start=DequeArm.wordRun 0 [] w := prepare_run w 0 [] allowed
  have size : start.length=w.length := List.length_map ..
  have yes : Cost xs p≤wordCost 0 [] (start++rest) := by
    rw [wordCost_append]
    simp only [Nat.zero_add,before,size]
    change _≤_+wordCost w.length _ (body++dropAll d)
    rw [wordCost_append]; omega
  have dom : (start++rest).length≤4*xs.length+p.length := by
    have num := eq.1
    simp [start,rest,dropAll,len]; omega
  exact Nat.le_trans yes (Nat.le_trans fee (Nat.mul_le_mul_left _ dom))

end DequeUnderAbs
