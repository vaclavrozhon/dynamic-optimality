import Geometry.BranchPacking

namespace DequeSplit
open DequeHeights

@[simp] theorem sizes_flat_tiers (d : Tiers) : sizes d.flatten=(tierSizes d).flatten := by
  induction d with
  | nil => rfl
  | cons c d ih => simp [sizes,tierSizes] at ih ⊢; exact ih

@[simp] theorem raw_flat_tiers (d : Tiers) : (raw d).flatten=d.flatten.flatten := by
  induction d with
  | nil => rfl
  | cons c d ih => simp [raw] at ih ⊢; exact ih

@[simp] theorem coarse_flat_tiers (d : Tiers) : (coarse d).flatten=tops d.flatten := by
  induction d with
  | nil => rfl
  | cons c d ih => simp [coarse,tops] at ih ⊢; exact ih

@[simp] theorem pieces_length (d : Tiers) : (tierSizes d).flatten.length=d.flatten.length := by
  rw [←sizes_flat_tiers]; exact List.length_map _

@[simp] theorem pieces_items (d : Tiers) : (tierSizes d).flatten.sum=(raw d).flatten.length := by
  rw [←sizes_flat_tiers,raw_flat_tiers,List.length_flatten]; rfl

theorem tier_sizes_pos {gs N div T b d} (pol : Policy gs N div) (lim : b+T.size≤N) (fit : TierFits div T b d) :
    TierPositive d ∧ (∀c∈d,c≠[]) ∧ Admissible gs b (sizes d.flatten) ∧ (raw d).flatten.length=T.size := by
  obtain ⟨sum,adm,nz⟩ := parts_shape pol T b lim
  rw [←fit] at sum adm nz
  rw [pieces_items] at sum
  rw [←sizes_flat_tiers] at adm
  refine ⟨?_,?_,adm,sum⟩
  · intro c m x q eq
    have w : x.length∈sizes d.flatten := List.mem_map_of_mem (List.mem_flatten.mpr ⟨c,m,q⟩)
    have p := adm.pos _ w; simp [eq] at p
  · intro c m eq
    have h := nz _ (List.mem_map_of_mem (f:=sizes) m)
    simp [eq,sizes] at h

theorem nonempty_coarse {d : Tiers} (h : ∀c∈d,c≠[]) : ∀c∈coarse d,c≠[] := by
  intro c m; obtain ⟨p,mp,rfl⟩:=List.mem_map.mp m; simpa [tops] using h p mp

theorem nonempty_raw {d : Tiers} (h : ∀c∈d,c≠[]) (p : TierPositive d) : ∀c∈raw d,c≠[] := by
  intro c m; obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  obtain ⟨r,mr⟩ := List.exists_mem_of_ne_nil q (h q mq)
  obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil r (p q mq r mr)
  exact List.ne_nil_of_mem (List.mem_flatten.mpr ⟨r,mr,mx⟩)

theorem homogeneous_charge (gs : List Span) (s : Int) (b : Nat) (cs : Blocks)
    (adm : Admissible gs b (sizes cs)) (bound : ∀x∈cs.flatten,x≤s) :
    contacts gs (marks s b cs.flatten) ≤ (tops cs).count s := by
  induction cs generalizing b with
  | nil => simp [tops,marks]
  | cons c cs ih =>
    have g := contacts_marks gs s b c adm.2.1
    have rest := ih (b+c.length) adm.2.2 (fun x m=>bound x (by simp [m]))
    have h := contacts_append gs (marks s b c) (marks s (b+c.length) cs.flatten)
    rw [List.flatten_cons,marks_append]
    simp only [tops,List.map_cons,List.count_cons] at rest ⊢
    by_cases zero : c.count s=0
    · simp [zero] at g; split <;> omega
    · have mem := List.count_pos_iff.mp (Nat.pos_of_ne_zero zero)
      have eq : top c=s := Int.le_antisymm (bound _ (by simp [top_mem (List.ne_nil_of_mem mem)])) (le_top mem)
      simp [zero] at g; simp [eq]; omega

theorem twolevel_charge {gs N div T b d} (pol : Policy gs N div) (lim : b+T.size≤N) (fit : TierFits div T b d)
    (s : Int) (bound : ∀x∈(raw d).flatten,x≤s) :
    contacts gs (marks s b (raw d).flatten) ≤ (coarse d).flatten.count s := by
  have adm := (tier_sizes_pos pol lim fit).2.2.1
  simpa only [raw_flat_tiers,coarse_flat_tiers] using homogeneous_charge gs s b d.flatten adm (by simpa using bound)

theorem Tree.groupCost_split (gs : List Span) (l r : Tree) (s : Int) (dir : Bool) (L R : List Int) (x : Int) (b : Nat)
    (n : L.length=l.size) :
    (node l s dir r).groupCost (L++x::R) b gs =
      let ls := scanBack s x L
      let rs := scanFrom s x R
      contacts gs (marks s b (ls++s::rs)) + l.groupCost ls b gs + r.groupCost rs (b+l.size+1) gs := by
  simp [Tree.groupCost,Tree.rows_split _ _ _ _ _ _ _ _ n,Nat.add_assoc]

theorem top_singleton (x : Int) : top [x]=x := by simp [top]

theorem scalar_left (s x : Int) (L : List Int) (cs : Blocks) (non : ∀c∈cs,c≠[])
    (fresh : ∀v∈L++x::cs.flatten,v<s) :
    1+(scanBack s x L).count s+(scanFrom s x cs.flatten).count s+bank (up s x cs)≤
      bank ((L++[x])::cs)+2*DequeUnderBoth.price s false x (tops ((L++[x])::cs)) := by
  have D : x≤top (L++[x]) := le_top (by simp)
  have own := source_left s x L (by
    intro v m; apply fresh; simp at m ⊢; exact m.elim Or.inl (fun e=>Or.inr (Or.inl e)))
  have others := up_fee s x cs non (fun v m=>fresh v (by simp [m]))
  simp [DequeUnderBoth.price,DequeUnderAbs.price,tops,Int.min_eq_left D] at others ⊢; omega

theorem scalar_right (s x : Int) (cs : Blocks) (R : List Int) (non : ∀c∈cs,c≠[])
    (fresh : ∀v∈cs.flatten++x::R,v<s) :
    1+(scanBack s x cs.flatten).count s+(scanFrom s x R).count s+bank (down s x cs)≤
      bank (cs++[x::R])+2*DequeUnderBoth.price s true x (tops (cs++[x::R])) := by
  have D : x≤top (x::R) := le_top (by simp)
  have own := DequeBlocks.source_pay s x R (fun v m=>fresh v (List.mem_append_right _ m))
  have others := down_fee s x cs non (fun v m=>fresh v (by simp [m]))
  simp [DequeUnderBoth.price,DequeUnderAbs.price,tops,bank,Int.min_eq_left D] at others ⊢; omega

end DequeSplit
