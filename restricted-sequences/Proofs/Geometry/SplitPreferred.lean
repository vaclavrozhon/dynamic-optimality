import Geometry.SplitCharge

/-! The full cost of literal Greedy splitting on arbitrary signed heights
is bounded by a constant times tree size plus the sum of all nonpreferred
subtree sizes. A macro deletion observes the block maximum, with the
physical pivot height as its possibly lower cutoff. -/
namespace DequeSplit
open DequeHeights

abbrev Program := DequeUnderBoth.Program

def coefficient := 2 + 4*DequeUnderBoth.coefficient

def Phase (T : Tree) (cs : Blocks) : Prop :=
  ∃p : Program, DequeUnderBoth.Legal (tops cs) p ∧ p.length=cs.length ∧
    T.cost cs.flatten ≤ coefficient*T.lightMass + bank cs + 2*DequeUnderBoth.cost (tops cs) p

theorem phase_bound {T cs} (shape : Fits T cs) (phase : Phase T cs) :
    T.cost cs.flatten ≤ coefficient*T.bill := by
  obtain ⟨p,legal,len,bound⟩ := phase
  have nr := shape.num
  have cnt : (tops cs).length=cs.length := by simp [tops]
  have money := DequeUnderBoth.cost_linear (tops cs) p legal (len.trans cnt.symm)
  have m := bank_le cs
  rw [shape.length] at m
  rw [cnt,len] at money
  have cap := Nat.mul_le_mul_left DequeUnderBoth.coefficient (show cs.length+cs.length≤T.size+T.size by omega)
  have val : coefficient*T.size=2*T.size+2*(DequeUnderBoth.coefficient*(T.size+T.size)) := by
    simp only [coefficient,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  rw [Tree.bill,Nat.mul_add,val]
  omega

private theorem sub_fresh {s : Int} {T : Tree} {old new : List Int}
    (lower : ∀v∈old,v<s) (higher : ∀t∈T.times,s<t)
    (origin : ∀v∈new,v=s ∨ v∈old) : T.Fresh new := by
  intro t ht v hv
  have st := higher t ht
  rcases origin v hv with rfl|m
  · exact st
  · exact Int.lt_trans (lower v m) st

private theorem child_forward {s b : Int} {T : Tree} {a : List Int}
    (lower : ∀v∈a,v<s) (higher : ∀t∈T.times,s<t) : T.Fresh (scanFrom s b a) :=
  sub_fresh lower higher (fun _ m=>scan_mem _ _ _ m)

private theorem child_back {s b : Int} {T : Tree} {a : List Int}
    (lower : ∀v∈a,v<s) (higher : ∀t∈T.times,s<t) : T.Fresh (scanBack s b a) := by
  apply sub_fresh lower higher
  intro v m
  simpa [or_comm] using scan_mem _ _ _ (List.mem_reverse.mp m)

private theorem nil_phase (cs : Blocks) (fit : Fits .nil cs) : Phase .nil cs := by
  have hs := fit.lengths
  cases cs with
  | nil => exact ⟨[],trivial,rfl,by simp [Tree.cost,Tree.lightMass,bank,DequeUnderBoth.cost]⟩
  | cons c cs => simp [sizes,Tree.widths] at hs

private theorem step_left (l r : Tree) (s x : Int) (L : List Int) (cs : Blocks)
    (len : L.length=l.size) (fits : Fits r cs)
    (fresh : ∀v∈L++x::cs.flatten,v<s)
    (light : l.cost (scanBack s x L) ≤ coefficient*l.bill)
    (path : Phase r (up s x cs)) : Phase (.node l s true r) ((L++[x])::cs) := by
  obtain ⟨p,pok,pn,pp⟩ := path
  have old : ∀v∈cs.flatten,v<s := fun v m=>fresh v (by simp [m])
  have src : ∀v∈L++[x],v<s := by
    intro v m; apply fresh; simp at m ⊢; exact m.elim Or.inl (fun e=>Or.inr (Or.inl e))
  have own := source_left s x L src
  have foreign := up_fee s x cs fits.non old
  have d : x ≤ top (L++[x]) := le_top (by simp)
  have label : min x (top (L++[x]))=x := Int.min_eq_left d
  have update : DequeUnderBoth.step s false x (tops ((L++[x])::cs)) = tops (up s x cs) := by
    rw [tops_up s x cs fits.non old]; simp [DequeUnderBoth.step,DequeUnderAbs.step,tops,label]
  have fee : DequeUnderBoth.price s false x (tops ((L++[x])::cs)) = 1+(scanFrom s x (tops cs)).count s := by
    simp [DequeUnderBoth.price,DequeUnderAbs.price,tops,label]
  have opN : (up s x cs).length=cs.length := by
    simpa [sizes] using congrArg List.length (sizes_up s x cs)
  have f : ∀v∈((L++[x])::cs).flatten,v<s := by simpa [List.append_assoc] using fresh
  have non : ∀c∈((L++[x])::cs),c≠[] := by
    intro c m; rcases List.mem_cons.mp m with rfl|m; simp; exact fits.non c m
  refine ⟨(s,false,x)::p,⟨fresh_tops s _ non f,by simp [tops],update ▸ pok⟩,by simp [pn,opN],?_⟩
  rw [DequeUnderBoth.cost,fee,update,bank_cons]
  rw [flatten_up s x cs fits.non] at pp
  simp only [List.flatten_cons,List.append_assoc,List.singleton_append,Tree.cost_split _ _ _ _ _ _ _ len]
  change 1+(scanBack s x L).count s+_+(l.cost (scanBack s x L))+_≤_
  change _ ≤ coefficient*(l.size+l.lightMass+r.lightMass)+_+_
  unfold Tree.bill at light
  rw [Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_add] at light
  omega

private theorem step_right (l r : Tree) (s x : Int) (cs : Blocks) (R : List Int)
    (fits : Fits l cs)
    (fresh : ∀v∈cs.flatten++x::R,v<s)
    (path : Phase l (down s x cs))
    (light : r.cost (scanFrom s x R) ≤ coefficient*r.bill) :
    Phase (.node l s false r) (cs++[x::R]) := by
  obtain ⟨p,pok,pn,pp⟩ := path
  have old : ∀v∈cs.flatten,v<s := fun v m=>fresh v (by simp [m])
  have src : ∀v∈x::R,v<s := fun v m=>fresh v (List.mem_append_right _ m)
  have own := DequeBlocks.source_pay s x R src
  have foreign := down_fee s x cs fits.non old
  have d : x ≤ top (x::R) := le_top (by simp)
  have label : min x (top (x::R))=x := Int.min_eq_left d
  have update : DequeUnderBoth.step s true x (tops (cs++[x::R])) = tops (down s x cs) := by
    rw [tops_down s x cs fits.non old]; simp [DequeUnderBoth.step,DequeUnderAbs.step,tops,label]
  have fee : DequeUnderBoth.price s true x (tops (cs++[x::R])) = 1+(scanFrom s x (tops cs).reverse).count s := by
    simp [DequeUnderBoth.price,DequeUnderAbs.price,tops,label]
  have opN : (down s x cs).length=cs.length := by simpa [sizes] using congrArg List.length (sizes_down s x cs)
  have f : ∀v∈(cs++[x::R]).flatten,v<s := by simpa using fresh
  have non : ∀c∈cs++[x::R],c≠[] := by
    intro c m; rcases List.mem_append.mp m with m|m; exact fits.non c m; simp_all
  refine ⟨(s,true,x)::p,⟨fresh_tops s _ non f,by simp [tops],update ▸ pok⟩,by simp [pn,opN],?_⟩
  rw [DequeUnderBoth.cost,fee,update,bank_append]
  rw [flatten_down s x cs fits.non] at pp
  change l.cost (scanBack s x cs.flatten)≤_ at pp
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    Tree.cost_split _ _ _ _ _ _ _ fits.length]
  change 1+(scanBack s x cs.flatten).count s+_+(l.cost (scanBack s x cs.flatten))+_≤_
  change _ ≤ coefficient*(r.size+l.lightMass+r.lightMass)+(bank cs+DequeBlocks.potential (x::R))+_
  unfold Tree.bill at light
  rw [Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_add] at light
  omega

/-- Each preferred path is represented by one under-threshold macro history.
The uncancelled cost of its discarded subtrees is paid at their true sizes. -/
theorem preferred_phase (T : Tree) (ord : T.ordered) (cs : Blocks)
    (fit : Fits T cs) (fresh : T.Fresh cs.flatten) : Phase T cs := by
  induction T generalizing cs with
  | nil => exact nil_phase cs fit
  | node l s dir r ih jh =>
    have lo := ord.2.1
    have ro := ord.2.2
    have lf : ∀t∈l.times,s<t := fun t m=>ord.1 t (List.mem_append_left _ m)
    have rf : ∀t∈r.times,s<t := fun t m=>ord.1 t (List.mem_append_right _ m)
    have old := fresh s (by simp [Tree.times])
    cases dir with
    | true =>
      obtain ⟨L,x,rs,rfl,len,fitR⟩ := left_shape fit
      simp only [List.flatten_cons,List.append_assoc,List.singleton_append] at old
      have left : ∀v∈L,v<s := fun v m=>old v (List.mem_append_left _ m)
      have right : ∀v∈rs.flatten,v<s := fun v m=>old v (by simp [m])
      have ln : (scanBack s x L).length=l.size := by simp [scanBack,len]
      obtain ⟨lc,fitL,els⟩ := pack_exists l _ ln
      have fh : l.Fresh lc.flatten := els ▸ child_back left lf
      have lb := phase_bound fitL (ih lo lc fitL fh)
      rw [els] at lb
      have rr : r.Fresh (up s x rs).flatten := by rw [flatten_up _ _ _ fitR.non]; exact child_forward right rf
      exact step_left l r s x L rs len fitR old lb (jh ro _ (fitR.up s x) rr)
    | false =>
      obtain ⟨ls,x,R,rfl,fitL,len⟩ := right_shape fit
      simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at old
      have left : ∀v∈ls.flatten,v<s := fun v m=>old v (List.mem_append_left _ m)
      have right : ∀v∈R,v<s := fun v m=>old v (by simp [m])
      have rn : (scanFrom s x R).length=r.size := by simp [len]
      obtain ⟨rc,fitR,ers⟩ := pack_exists r _ rn
      have fh : r.Fresh rc.flatten := ers ▸ child_forward right rf
      have rb := phase_bound fitR (jh ro rc fitR fh)
      rw [ers] at rb
      have ll : l.Fresh (down s x ls).flatten := by rw [flatten_down _ _ _ fitL.non]; exact child_back left lf
      exact step_right l r s x ls R fitL old (ih lo _ (fitL.down s x) ll) rb

/-- Absolute preferred-path bound on the original, uncontracted Greedy split cost. -/
theorem preferred_bound (T : Tree) (xs : List Int) (n : xs.length=T.size)
    (ord : T.ordered) (fresh : T.Fresh xs) : T.cost xs≤coefficient*(T.size+T.lightMass) := by
  obtain ⟨cs,fit,e⟩ := pack_exists T xs n
  have p := phase_bound fit (preferred_phase T ord cs fit (e ▸ fresh))
  simpa [e,Tree.bill] using p

end DequeSplit
