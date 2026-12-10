import Geometry.TraversalPorts

/-! The whole-population version of top pruning gives a recursion on the size
of each actual detached subtree. The bound inside a detached subtree is used
with coefficient precisely one. -/
namespace DequeSplit.Fringe
open DequeHeights DequeSplit
namespace Cut

def retainSize (t : Nat) : Tree → Cut
  | .nil => .empty
  | .node l s d r =>
    if t < (Tree.node l s d r).size then
      .node (retainSize t l) s d (retainSize t r)
    else .port l s d r

@[simp] theorem retainSize_fine (t : Nat) (T : Tree) : (retainSize t T).fine=T := by
  induction T <;> simp_all [retainSize,fine]; split <;> simp_all [fine]

theorem size_inactive (t : Nat) (T : Tree) (le : T.size≤t) :
    (retainSize t T).high=.nil := by
  cases T <;> simp [retainSize,Nat.not_lt_of_le le,high]

@[simp] theorem size_high_pos (t : Nat) (T : Tree) :
    0<(retainSize t T).high.size ↔ t<T.size := by
  cases T with
  | nil => simp [retainSize,high,Tree.size]
  | node l s d r =>
    by_cases yes : t<(Tree.node l s d r).size
    · rw [retainSize,ite_eq_left yes]
      simp only [high,Tree.size] at yes ⊢; omega
    · rw [retainSize,ite_eq_right yes]
      simp only [high,Tree.size] at yes ⊢; omega

theorem size_reserve (t : Nat) (T : Tree) :
    (if t<T.size then ((retainSize t T).high.branchCount+1)*(t+1) else 0) ≤ T.size := by
  induction T with
  | nil => simp [Tree.size]
  | node l s d r ih jh =>
    by_cases q : t<(Tree.node l s d r).size
    · simp only [q,ite_true,retainSize,high]
      by_cases ql : t<l.size <;> by_cases qr : t<r.size
      · simp only [ql,qr,ite_true] at ih jh
        have lpos := (size_high_pos t l).2 ql
        have rpos := (size_high_pos t r).2 qr
        have keep : (1+(retainSize t l).high.branchCount+(retainSize t r).high.branchCount+1)*(t+1) =
            ((retainSize t l).high.branchCount+1)*(t+1)+((retainSize t r).high.branchCount+1)*(t+1) := by
          rw [←Nat.add_mul]
          congr 1; omega
        simpa only [Tree.branchCount,lpos,rpos,and_self,ite_true,keep,Tree.size] using
          (show ((retainSize t l).high.branchCount+1)*(t+1)+((retainSize t r).high.branchCount+1)*(t+1) ≤
            l.size+1+r.size from by omega)
      · have inactive := size_inactive t r (Nat.le_of_not_gt qr)
        simp only [ql,ite_true] at ih
        simp only [Tree.branchCount,inactive,Tree.size,Nat.lt_irrefl,and_false,ite_false,Nat.zero_add,Nat.add_zero]
        omega
      · have inactive := size_inactive t l (Nat.le_of_not_gt ql)
        simp only [qr,ite_true] at jh
        simp only [Tree.branchCount,inactive,Tree.size,Nat.lt_irrefl,false_and,ite_false,Nat.zero_add,Nat.add_zero]
        omega
      · have il := size_inactive t l (Nat.le_of_not_gt ql)
        have ir := size_inactive t r (Nat.le_of_not_gt qr)
        simpa only [Tree.branchCount,il,ir,Tree.size,Nat.lt_irrefl,and_self,ite_false,Nat.zero_add,
          Nat.one_mul] using Nat.succ_le_of_lt q
    · simp [q]

theorem size_fork_charge (t : Nat) (T : Tree) :
    (retainSize t T).high.branchCount*(t+1)≤T.size := by
  have h := size_reserve t T
  by_cases q : t<T.size
  · simp only [q,ite_true,Nat.add_mul,Nat.one_mul] at h; omega
  · simp [size_inactive _ _ (Nat.le_of_not_gt q),Tree.branchCount]

def localBelow (t k : Nat) := ∀ (T : Tree) (xs : List Int),
    T.size≤t → xs.length=T.size → T.ordered → T.Fresh xs → T.cost xs≤k*T.size

theorem internal_small (t k : Nat) (localBound : localBelow t k) (T : Tree) (hs : List Int)
    (dim : hs.length=T.size) (ord : T.ordered) (fresh : T.Fresh hs) :
    (retainSize t T).internal hs ≤ k*T.size := by
  induction T generalizing hs with
  | nil => simp [retainSize,internal,Tree.size]
  | node l s d r ih jh =>
    by_cases q : t<(Tree.node l s d r).size
    · obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions hs _ _ dim
      have f := fresh s (by simp [Tree.times])
      have fl : ∀v∈L,v<s := fun v m=>f v (by simp [m])
      have fr : ∀v∈R,v<s := fun v m=>f v (by simp [m])
      have hl : ∀z∈l.times,s<z := fun z m=>ord.1 z (List.mem_append_left _ m)
      have hr : ∀z∈r.times,s<z := fun z m=>ord.1 z (List.mem_append_right _ m)
      have a := ih (scanBack s x L) (by simpa [scanBack] using nl) ord.2.1 (after_fresh_back fl hl)
      have b := jh (scanFrom s x R) (by simpa using nr) ord.2.2 (after_fresh fr hr)
      rw [retainSize,ite_eq_left q,internal_node _ _ _ _ _ _ _ (by simpa using nl)]
      simp only [Tree.size,Nat.mul_add,Nat.mul_one]
      omega
    · simpa [retainSize,q,internal,fine] using localBound _ hs (Nat.le_of_not_gt q) dim ord fresh

theorem high_coarse_time (F : Cut) {t : Int} (m : t∈F.high.times) : t∈F.coarse.times := by
  induction F with
  | empty | port => simp_all [high,Tree.times]
  | node l s d r ih jh =>
    simp only [high,Tree.times,List.mem_cons,List.mem_append] at m
    simp only [coarse,Tree.times,List.mem_cons,List.mem_append]
    exact m.imp_right (Or.imp ih jh)

theorem high_ordered (F : Cut) (ord : F.coarse.ordered) : F.high.ordered := by
  induction F with
  | empty | port => trivial
  | node l s d r ih jh =>
    refine ⟨?_,ih ord.2.1,jh ord.2.2⟩
    intro t m
    apply ord.1
    exact List.mem_append.mpr ((List.mem_append.mp m).imp (high_coarse_time l) (high_coarse_time r))

theorem high_fresh (F : Cut) (hs : List Int) (n : hs.length=F.coarse.size)
    (fresh : F.coarse.Fresh hs) : F.high.Fresh (tops (F.owned hs)) := by
  intro t mt x mx
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp mx
  apply fresh t (high_coarse_time F mt)
  rw [←(owned_spec F hs n).2.1]
  exact List.mem_append_left _ (List.mem_flatten.mpr ⟨c,m,top_mem (owned_non F hs n c m)⟩)

theorem ports_le_fine (F : Cut) : F.ports≤F.fine.size := by
  induction F <;> simp_all [ports,fine,Tree.size] <;> omega

/-- One step with coefficient one on the smaller population bound.
The parameter t in the generalized bound is a price per true fork. -/
theorem local_step (N t k A : Nat) (small : localBelow t k)
    (sparse : ∀ (T : Tree) (C : Ceilings) (xs : List Int),T.size≤N → xs.length=T.size →
      T.ordered → T.Fresh xs → T.genCost C xs 0 ≤ A*(T.size+T.branchCount*(t+1))) :
    localBelow N (k+12*A+6) := by
  intro T hs size dim ord fresh
  let F := retainSize t T
  have fine : F.fine=T := retainSize_fine t T
  have nf : hs.length=F.fine.size := fine ▸ dim
  have ofi : F.fine.ordered := fine ▸ ord
  have ffi : F.fine.Fresh hs := fine ▸ fresh
  obtain ⟨C,cost⟩ := contraction_high F hs 0 nf ofi ffi
  let xs := tops (F.parts hs)
  have nx : xs.length=F.coarse.size := by
    simpa [xs,tops,sizes] using congrArg List.length (parts_spec nf).1
  have nh : (tops (F.owned xs)).length=F.high.size := by
    simpa [tops,sizes,owned_num] using congrArg List.length (owned_spec F xs nx).1
  have sh : F.high.size≤T.size := fine ▸ high_size_le F
  have ch : F.high.branchCount*(t+1)≤T.size := size_fork_charge t T
  have top := sparse F.high C (tops (F.owned xs)) (Nat.le_trans sh size) nh
    (high_ordered F (coarse_ordered F ofi)) (high_fresh F xs nx (coarse_fresh F hs nf ffi))
  have cb : 3*2*F.high.genCost C (tops (F.owned xs)) 0 ≤ 12*A*T.size := by
    have pay := Nat.mul_le_mul_left A (show F.high.size+F.high.branchCount*(t+1)≤2*T.size by omega)
    rw [Nat.mul_left_comm] at pay
    have z := Nat.le_trans top pay
    calc
      _ ≤ 6*(2*(A*T.size)) := Nat.mul_le_mul_left _ z
      _ = _ := by simp only [Nat.mul_assoc]; omega
  have bankBound := bank_le (F.parts hs)
  rw [(parts_spec nf).2,dim] at bankBound
  have internalBound := internal_small t k small T hs dim ord fresh
  have pp2 : F.ports≤T.size := fine ▸ ports_le_fine F
  change F.internal hs≤k*T.size at internalBound
  change F.fine.cost hs≤F.internal hs+bank (F.parts hs)+6*F.high.genCost C (tops (F.owned xs)) 0+2*F.ports at cost
  rw [fine] at cost
  simp only [Nat.add_mul]
  omega

/-- Iterating the preceding bound along any scale sequence pays one
constant per scale and never multiplies the smaller-tree coefficient. -/
theorem iterate_scales (scale : Nat→Nat) (k A : Nat) (baseCase : localBelow (scale 0) k)
    (sparse : ∀ i (T : Tree) (C : Ceilings) (xs : List Int),T.size≤scale (i+1) →
      xs.length=T.size → T.ordered → T.Fresh xs →
      T.genCost C xs 0≤ A*(T.size+T.branchCount*(scale i+1))) (i : Nat) :
    localBelow (scale i) (k+i*(12*A+6)) := by
  induction i with
  | zero => simpa using baseCase
  | succ i ih =>
    have step := local_step (scale (i+1)) (scale i) _ A ih (sparse i)
    simpa [Nat.succ_mul,Nat.add_assoc] using step

end Cut
end DequeSplit.Fringe
