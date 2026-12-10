import Geometry.GroupPayments

namespace DequeSplit
open DequeHeights

@[simp] theorem left_raw (L : Blocks) (x : Int) (rs : Tiers) :
    (raw ((L++[[x]])::rs)).flatten=L.flatten++x::(raw rs).flatten := by
  simp [raw,List.append_assoc]
@[simp] theorem right_raw (ls : Tiers) (x : Int) (R : Blocks) :
    (raw (ls++[[x]::R])).flatten=(raw ls).flatten++x::R.flatten := by simp [raw]
@[simp] theorem left_coarse (L : Blocks) (x : Int) (rs : Tiers) :
    coarse ((L++[[x]])::rs)=(tops L++[x])::coarse rs := by simp [coarse,tops,top_singleton]
@[simp] theorem right_coarse (ls : Tiers) (x : Int) (R : Blocks) :
    coarse (ls++[[x]::R])=coarse ls++[x::tops R] := by simp [coarse,tops,top_singleton]

theorem scan_upper {s b : Int} {xs : List Int} (fresh : ∀v∈xs,v<s) : ∀v∈scanFrom s b xs,v≤s := by
  intro v m; rcases scan_mem s b xs m with rfl|m; omega; exact Int.le_of_lt (fresh v m)

theorem scanBack_upper {s b : Int} {xs : List Int} (fresh : ∀v∈xs,v<s) : ∀v∈scanBack s b xs,v≤s := by
  have h := scan_upper (s:=s) (b:=b) (xs:=xs.reverse) (by simpa using fresh)
  simpa [scanBack] using h

theorem left_turn {gs N div l r s b L x rs} (pol : Policy gs N div) (lim : b+(Tree.node l s true r).size≤N)
    (fit : TierFits div (.node l s true r) b ((L++[[x]])::rs))
    (old : ∀v∈L.flatten++x::(raw rs).flatten,v<s) :
    let src := (L++[[x]])::rs
    let post := tierUp s x rs
    let row := marks s b (scanBack s x L.flatten++s::scanFrom s x (raw rs).flatten)
    contacts gs row+bank (coarse post)≤bank (coarse src)+2*DequeUnderBoth.price s false x (tops (coarse src)) := by
  obtain ⟨allP,allN,_⟩ := tier_sizes_pos pol lim fit
  have p : Positive L := fun a m=>allP _ List.mem_cons_self a (List.mem_append_left _ m)
  have rp : TierPositive rs := fun a m=>allP a (by simp [m])
  have non : ∀a∈rs,a≠[] := fun a m=>allN a (by simp [m])
  have fL : ∀v∈L.flatten,v<s := fun v m=>old v (List.mem_append_left _ m)
  have fR : ∀v∈(raw rs).flatten,v<s := fun v m=>old v (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  let front := down s x L
  let tail := tierUp s x rs
  let post := (front++[[s]])::tail
  have shape : TierFits div (.node l s true r) b post := by
    have same : tierSizes post=tierSizes ((L++[[x]])::rs) := by
      change (sizes (front++[[s]]))::tierSizes tail=(sizes (L++[[x]]))::tierSizes rs
      rw [show tierSizes tail=tierSizes rs from tierSizes_up ..]
      have h := sizes_down s x L
      simpa [sizes,front] using h
    exact same.trans fit
  have LL : front.flatten=scanBack s x L.flatten := flatten_down s x L p
  have RR : (raw tail).flatten=scanFrom s x (raw rs).flatten := by rw [show raw tail=up s x (raw rs) from tierUp_raw _ _ _ rp,flatten_up _ _ _ (nonempty_raw non rp)]
  have state : (raw post).flatten=scanBack s x L.flatten++s::scanFrom s x (raw rs).flatten := by
    rw [show post=(front++[[s]])::tail from rfl,left_raw,LL,RR]
  have bound : ∀v∈(raw post).flatten,v≤s := by
    rw [state]; intro v m; rcases List.mem_append.mp m with m|m
    · exact scanBack_upper fL v m
    · rcases List.mem_cons.mp m with rfl|m; omega; exact scan_upper fR v m
  have hit := twolevel_charge pol lim shape s bound
  have fore := coarse_fresh rs rp fR
  have fl : ∀v∈tops L,v<s := by intro v m; obtain ⟨c,q,rfl⟩:=List.mem_map.mp m; exact fL _ (List.mem_flatten.mpr ⟨c,q,top_mem (p c q)⟩)
  have xx := old x (by simp)
  have step := scalar_left s x (tops L) (coarse rs) (nonempty_coarse non) (by
    intro v m; rcases List.mem_append.mp m with m|m; exact fl v m; rcases List.mem_cons.mp m with rfl|m; exact xx; exact fore v m)
  have ec : coarse tail=up s x (coarse rs) := tierUp_coarse _ _ _ rp fR
  have ef : tops front=scanBack s x (tops L) := tops_down _ _ _ p fL
  rw [state] at hit
  change _≤_ at hit
  rw [show post=(front++[[s]])::tail from rfl,left_coarse,ec,ef,List.flatten_cons,List.count_append,List.count_append,
     flatten_up _ _ _ (nonempty_coarse non)] at hit
  simp only [List.count_singleton,beq_self_eq_true,ite_true] at hit
  dsimp only
  rw [left_coarse,show coarse (tierUp s x rs)=_ from ec]
  omega

theorem right_turn {gs N div l r s b ls x R} (pol : Policy gs N div) (lim : b+(Tree.node l s false r).size≤N)
    (fit : TierFits div (.node l s false r) b (ls++[[x]::R]))
    (old : ∀v∈(raw ls).flatten++x::R.flatten,v<s) :
    let src := ls++[[x]::R]
    let post := tierDown s x ls
    let row := marks s b (scanBack s x (raw ls).flatten++s::scanFrom s x R.flatten)
    contacts gs row+bank (coarse post)≤bank (coarse src)+2*DequeUnderBoth.price s true x (tops (coarse src)) := by
  obtain ⟨allP,allN,_⟩ := tier_sizes_pos pol lim fit
  have p : Positive R := fun a m=>allP ([x]::R) (by simp) a (List.mem_cons_of_mem _ m)
  have lp : TierPositive ls := fun a m=>allP a (List.mem_append_left _ m)
  have non : ∀a∈ls,a≠[] := fun a m=>allN a (List.mem_append_left _ m)
  have fL : ∀v∈(raw ls).flatten,v<s := fun v m=>old v (List.mem_append_left _ m)
  have fR : ∀v∈R.flatten,v<s := fun v m=>old v (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  let front := tierDown s x ls
  let tail := up s x R
  let post := front++[[s]::tail]
  have shape : TierFits div (.node l s false r) b post := by
    have same : tierSizes post=tierSizes (ls++[[x]::R]) := by
      have orig := tierSizes_down s x ls
      have h := sizes_up s x R
      simp only [post,front,tail,tierSizes,List.map_append,List.map_cons,List.map_nil,sizes,List.length_singleton] at orig h ⊢
      rw [orig,h]
    exact same.trans fit
  have LL : (raw front).flatten=scanBack s x (raw ls).flatten := by rw [show raw front=down s x (raw ls) from tierDown_raw _ _ _ lp,flatten_down _ _ _ (nonempty_raw non lp)]; rfl
  have RR : tail.flatten=scanFrom s x R.flatten := flatten_up s x R p
  have state : (raw post).flatten=scanBack s x (raw ls).flatten++s::scanFrom s x R.flatten := by
    rw [show post=front++[[s]::tail] from rfl,right_raw,LL,RR]
  have bound : ∀v∈(raw post).flatten,v≤s := by
    rw [state]; intro v m; rcases List.mem_append.mp m with m|m
    · exact scanBack_upper fL v m
    · rcases List.mem_cons.mp m with rfl|m; omega; exact scan_upper fR v m
  have hit := twolevel_charge pol lim shape s bound
  have fore := coarse_fresh ls lp fL
  have fr : ∀v∈tops R,v<s := by intro v m; obtain ⟨c,q,rfl⟩:=List.mem_map.mp m; exact fR _ (List.mem_flatten.mpr ⟨c,q,top_mem (p c q)⟩)
  have xx := old x (by simp)
  have step := scalar_right s x (coarse ls) (tops R) (nonempty_coarse non) (by
    intro v m; rcases List.mem_append.mp m with m|m; exact fore v m; rcases List.mem_cons.mp m with rfl|m; exact xx; exact fr v m)
  have ec : coarse front=down s x (coarse ls) := tierDown_coarse _ _ _ lp fL
  have ef : tops tail=scanFrom s x (tops R) := tops_up _ _ _ p fR
  rw [state] at hit
  rw [show post=front++[[s]::tail] from rfl,right_coarse,ec,ef,List.flatten_append,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.count_append,List.count_cons_self,
    flatten_down _ _ _ (nonempty_coarse non)] at hit
  change _≤(scanBack s x (coarse ls).flatten).count s+(_+1) at hit
  dsimp only
  rw [right_coarse,show coarse (tierDown s x ls)=_ from ec]
  omega

end DequeSplit
