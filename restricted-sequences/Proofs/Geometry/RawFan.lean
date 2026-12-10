import Std

/-! Raw physical adjacency on one normalized Greedy stack. Natural numbers
name deletion dates. The hypotheses describe the per-operation scans and
LIFO inventory. The fan and crossing conclusions are proved from these. -/
namespace DequeRawFan

attribute [local instance] Classical.propDecidable

/-- The old height before row `t`, for birth stamp `b` and actual hits `hit`.
This definition is also meaningful at times outside the lifetime. -/
noncomputable def lastBefore (b : Nat) (hit : Nat → Prop) : Nat → Nat
  | 0 => b
  | t+1 => if hit t then max (lastBefore b hit t) t else lastBefore b hit t

private theorem last_birth {b t : Nat} {hit : Nat → Prop} : b ≤ lastBefore b hit t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => simp only [lastBefore]; split <;> omega

private theorem last_self {b t : Nat} {hit : Nat → Prop} : lastBefore b hit t ≤ max b (t-1) := by
  induction t with
  | zero => simp [lastBefore]
  | succ t ih => simp only [lastBefore]; split <;> omega

private theorem last_mono {b t u : Nat} {hit : Nat → Prop} (le : t ≤ u) :
    lastBefore b hit t ≤ lastBefore b hit u := by
  induction u with
  | zero =>
    have eq : t=0 := by omega
    subst t; exact Nat.le_refl _
  | succ u ih =>
    by_cases eq : t=u+1
    · simp [eq]
    have old := ih (by omega)
    simp only [lastBefore]; split <;> omega

private theorem last_contains {b t u : Nat} {hit : Nat → Prop} (hv : hit t) (lt : t < u) :
    t ≤ lastBefore b hit u := by
  have hs : t ≤ lastBefore b hit (t+1) := by simp only [lastBefore,ite_eq_left hv]; exact Nat.le_max_right _ _
  exact Nat.le_trans hs (last_mono lt)

private theorem last_occurs {b t : Nat} {hit : Nat → Prop} (h : b < lastBefore b hit t) :
    hit (lastBefore b hit t) := by
  induction t with
  | zero => simp [lastBefore] at h
  | succ t ih =>
    by_cases hs : hit t
    · simp only [lastBefore, ite_eq_left hs] at h ⊢
      by_cases ht : lastBefore b hit t ≤ t
      · simpa [Nat.max_eq_right ht] using hs
      · simp only [Nat.max_eq_left (by omega : t≤lastBefore b hit t)] at h ⊢
        exact ih h
    · simp only [lastBefore, ite_eq_right hs] at h ⊢
      exact ih h

/-- Live keys are exactly the present half-open birth/death intervals, checked
before an operation. `parent` is the actual immediately older live key. -/
structure Arm where
  key : Nat → Prop
  birth : Nat → Nat
  parent : Nat → Nat
  near : Nat → Prop
  Hit : Nat → Nat → Prop
  liveHit : ∀ {t x}, Hit t x → key x ∧ birth x < t ∧ t ≤ x
  deathNear : ∀ {x}, key x → near x
  nearSource : ∀ {t}, near t → key t ∧ birth t < t
  nested : ∀ {x y t}, key x → birth x < t → t ≤ x → key y → birth y < t → t ≤ y → x < y → birth y < birth x
  older : ∀ {x y}, key x → birth x < x → key y → birth y < x → x < y →
    x < parent x ∧ key (parent x) ∧ birth (parent x) < birth x ∧ parent x ≤ y
  nearHit : ∀ {t x}, near t → key x → birth x < t → t ≤ x →
    (Hit t x ↔ ∀ y, key y → birth y<t → t≤y → y<x →
      lastBefore (birth y) (fun s => Hit s y) t < lastBefore (birth x) (fun s => Hit s x) t)
  farHigher : ∀ {t x y}, ¬near t → Hit t x → key y → birth y<t → t≤y → x<y →
      lastBefore (birth y) (fun s => Hit s y) t < lastBefore (birth x) (fun s => Hit s x) t

namespace Arm
variable (A : Arm)

def Alive (t x : Nat) : Prop := A.key x ∧ A.birth x < t ∧ t ≤ x
noncomputable abbrev Ht (t x : Nat) : Nat := lastBefore (A.birth x) (fun s => A.Hit s x) t

def AdjAt (t p z : Nat) : Prop :=
  p < z ∧ A.Hit t p ∧ A.Hit t z ∧ ∀ w, p<w → w<z → ¬A.Hit t w

def Adj (p z : Nat) : Prop := ∃ t, A.AdjAt t p z

theorem live {t x} (h : A.Hit t x) : A.Alive t x := A.liveHit h

theorem nesting {x y t} (hx : A.Alive t x) (hy : A.Alive t y) (lt : x<y) :
    A.birth y < A.birth x := A.nested hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2 lt

theorem clock {t x} (hx : A.Alive t x) : A.Ht t x < t := by
  have h := @last_self (A.birth x) t (fun s => A.Hit s x)
  have := hx.2.1
  dsimp [Ht]; omega

theorem stamped {u t x} (h : A.Hit u x) (lt : u<t) : u ≤ A.Ht t x := last_contains h lt

theorem birth_le {t x} : A.birth x ≤ A.Ht t x := last_birth

theorem monotone {t u x} (le : t≤u) : A.Ht t x ≤ A.Ht u x := last_mono le

theorem stamp_hit {t x} (h : A.birth x < A.Ht t x) : A.Hit (A.Ht t x) x := last_occurs h

theorem near_iff {t x} (hn : A.near t) (hx : A.Alive t x) :
    A.Hit t x ↔ ∀ y, A.Alive t y → y<x → A.Ht t y < A.Ht t x := by
  constructor
  · intro h y hy lt; exact (A.nearHit hn hx.1 hx.2.1 hx.2.2).mp h y hy.1 hy.2.1 hy.2.2 lt
  · intro h; apply (A.nearHit hn hx.1 hx.2.1 hx.2.2).mpr
    intro y hy hb hd lt; exact h y ⟨hy,hb,hd⟩ lt

theorem far_before {t x y} (hn : ¬A.near t) (hh : A.Hit t x) (hy : A.Alive t y) (lt : x<y) :
    A.Ht t y < A.Ht t x := A.farHigher hn hh hy.1 hy.2.1 hy.2.2 lt

theorem near_self {t} (hn : A.near t) : A.Alive t t := ⟨(A.nearSource hn).1,(A.nearSource hn).2,Nat.le_refl _⟩

theorem earlierLive {p z u t} (hp : A.Alive u p) (hz : A.Alive u z) (lt : p<z)
    (start : A.birth p<t) (stop : t≤z) : A.Alive t z := by
  exact ⟨hz.1,Nat.lt_trans (A.nesting hp hz lt) start,stop⟩

theorem parentInfo {u p z} (hp : A.Alive u p) (hz : A.Alive u z) (lt : p<z) :
    p < A.parent p ∧ A.key (A.parent p) ∧ A.birth (A.parent p) < A.birth p ∧ A.parent p ≤ z := by
  apply A.older hp.1 (by have := hp.2; omega) hz.1 _ lt
  have hb := A.nesting hp hz lt
  have := hp.2; omega

theorem parentOld {u p z x} (hp : A.Alive u p) (hz : A.Alive u z) (pz : p<z)
    (hx : A.Alive (A.parent p) x) : A.birth x < A.birth p := by
  obtain ⟨pp,k,b,_⟩ := A.parentInfo hp hz pz
  have hpp : A.Alive (A.parent p) (A.parent p) := ⟨k,by have := hp.2; omega,Nat.le_refl _⟩
  by_cases eq : x=A.parent p
  · simpa [eq] using b
  · have := A.nesting hpp hx (by have := hx.2.2; omega)
    omega

/-- A high near guard and a high far guard (which need not be the same
identities throughout) protect an unedited interior throughout a time range. -/
private theorem shield {u v w} (hw : A.Alive u w)
    (nearGuard : ∀ t, u<t → t<v → A.near t → ∃ g, A.Alive t g ∧ g<w ∧ u≤A.Ht t g)
    (farGuard : ∀ t, u<t → t<v → ¬A.near t → ∃ g, A.Alive t g ∧ w<g ∧ u≤A.Ht t g) :
    ∀ t, u<t → t≤v → A.Ht t w=A.Ht (u+1) w ∧ (t<v → ¬A.Hit t w) := by
  have limit : A.Ht (u+1) w ≤ u := by
    have h := @last_self (A.birth w) (u+1) (fun s => A.Hit s w)
    have := hw.2.1
    dsimp [Ht]; omega
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro ut tv
    have same : A.Ht (t+1) w=A.Ht (u+1) w := by
      by_cases eq : t=u
      · rw [eq]
      · obtain ⟨old,spare⟩ := ih (by omega) (by omega)
        dsimp only [Ht] at old ⊢
        rw [lastBefore, ite_eq_right_iff.mpr (fun yes => False.elim (spare (by omega) yes))]
        exact old
    refine ⟨same,?_⟩
    intro sv hit
    by_cases hn : A.near (t+1)
    · obtain ⟨g,hg,left,high⟩ := nearGuard (t+1) ut sv hn
      have low := ((A.near_iff hn (A.live hit)).mp hit) g hg left
      omega
    · obtain ⟨g,hg,right,high⟩ := farGuard (t+1) ut sv hn
      have low := A.far_before hn hit hg right
      omega

/-- The retired endpoint's parent, when it exists, really is the first old
source after its death. Every intermediate true near source was born later. -/
theorem fresh_between {u p z t} (hp : A.Alive u p) (_hz : A.Alive u z) (_pz : p<z)
    (pt : p<t) (tr : t<A.parent p) (hn : A.near t) : p≤A.birth t := by
  by_cases lt : A.birth t<p
  · obtain ⟨kt,bt⟩ := A.nearSource hn
    have hp' := A.older hp.1 (by have := hp.2; omega) kt lt pt
    omega
  · omega

/-- Every old key between two co-hits keeps its post-row height through
inspection immediately before the parent's true pop. -/
theorem protected_interval {u p z w} (bp : A.Hit u p) (bz : A.Hit u z)
    (hw : A.Alive u w) (pw : p<w) (wz : w<z) :
    ∀ t, u<t → t≤A.parent p → A.Ht t w=A.Ht (u+1) w ∧ (t<A.parent p → ¬A.Hit t w) := by
  have hp := A.live bp; have hz := A.live bz
  obtain ⟨pr,_,_,rz⟩ := A.parentInfo hp hz (by omega)
  have rw' := (A.parentInfo hp hw pw).2.2.2
  apply A.shield hw
  · intro t ut tr hn
    by_cases tp : t≤p
    · exact ⟨p,⟨hp.1,by have := hp.2.1; omega,tp⟩,pw,A.stamped bp ut⟩
    · refine ⟨t,A.near_self hn,by omega,?_⟩
      have fresh := A.fresh_between hp hz (by omega) (by omega) tr hn
      have born := A.birth_le (t:=t) (x:=t)
      have := hp.2.2; omega
  · intro t ut tr _
    exact ⟨z,⟨hz.1,by have := hz.2.1; omega,by omega⟩,wz,A.stamped bz ut⟩

theorem cold_on_release {u p z w} (adj : A.AdjAt u p z) (hw : A.Alive u w)
    (pw : p<w) (wz : w<z) : A.Ht (A.parent p) w < u := by
  rcases adj with ⟨pz,bp,bz,between⟩
  have hp := A.live bp; have hz := A.live bz
  have pr := (A.parentInfo hp hz pz).1
  obtain ⟨same,_⟩ := A.protected_interval bp bz hw pw wz (A.parent p) (by have := hp.2.2; omega) (Nat.le_refl _)
  have spare := between w pw wz
  have eq : A.Ht (u+1) w=A.Ht u w := by
    simp [Ht,lastBefore,spare]
  rw [same,eq]; exact A.clock hw

/-- A raw cohit is still a strict record on the actual parent's near row.
Its pre-scan height exceeds the birth stamp of its old neighbor. -/
theorem neighbor_record {u p z} (edge : A.AdjAt u p z) :
    A.Hit (A.parent p) z ∧ A.birth p < A.Ht (A.parent p) z := by
  obtain ⟨pz,bp,bz,skip⟩ := edge
  have hp := A.live bp; have hz := A.live bz
  obtain ⟨pr,k,_,rz⟩ := A.parentInfo hp hz pz
  have ur : u<A.parent p := by have := hp.2.2; omega
  have hot := A.stamped bz ur
  have zalive := A.earlierLive hp hz pz (by have := hp.2.1; omega) rz
  refine ⟨(A.near_iff (A.deathNear k) zalive).mpr ?_,by have := hp.2.1; omega⟩
  intro w hw wz
  have pw : p<w := by have := hw.2.2; omega
  have wb := A.parentOld hp hz pz hw
  have wat : A.Alive u w := ⟨hw.1,by have := hp.2.1; omega,by have := hw.2.2; omega⟩
  have cold := A.cold_on_release ⟨pz,bp,bz,skip⟩ wat pw wz
  omega

/-- In a strict crossing of two physical cohit edges the right-starting
edge is realized after the earlier-starting lifetime has already died. -/
theorem crossing_after {u v a b c d} (ac : A.AdjAt u a c) (bd : A.AdjAt v b d)
    (ab : a<b) (bc : b<c) (cd : c<d) : a<v := by
  obtain ⟨ac',au,cu,cut⟩ := ac
  obtain ⟨bd',bv,dv,cut'⟩ := bd
  have la := A.live au; have lc := A.live cu
  have lb := A.live bv; have ld := A.live dv
  by_cases vu : v<u
  · have bu : A.Alive u b := ⟨lb.1,by have := lb.2.1; omega,by have := la.2.2; omega⟩
    have cv : A.Alive v c := A.earlierLive bu lc bc lb.2.1 (by have := lb.2.2; omega)
    have pr := (A.parentInfo lb ld bd').1
    have done := (A.protected_interval bv dv cv bc cd u vu (by have := la.2.2; omega)).2
    exact False.elim (done (by have := la.2.2; omega) cu)
  · by_cases eq : v=u
    · subst v; exact False.elim (cut b ab bc bv)
    · apply Classical.byContradiction
      intro stop
      have av : A.Alive v a := ⟨la.1,by have := la.2.1; omega,by omega⟩
      have bu : A.Alive u b := A.earlierLive av lb ab la.2.1 (by have := la.2.2; omega)
      have pr := (A.parentInfo la lc ac').1
      have done := (A.protected_interval au cu bu ab bc v (by omega) (by omega)).2
      exact done (by omega) bv

/-- Distinct visits installing increasingly distant neighbors happen in
strictly increasing physical time, even if the directions of the visits differ. -/
theorem neighbor_dates {p c e t v} (ac : A.AdjAt t p c) (ae : A.AdjAt v p e)
    (ce : c<e) : t<v := by
  obtain ⟨pc,pt,ct,_⟩ := ac
  obtain ⟨pe,pv,ev,skip⟩ := ae
  have lp := A.live pt; have lc := A.live ct; have lpv := A.live pv
  by_cases eq : t=v
  · subst v; exact False.elim (skip c pc ce ct)
  · by_cases vt : v<t
    · have cv := A.earlierLive lp lc pc lpv.2.1 (by have := lpv.2.2; omega)
      have pr := (A.parentInfo lp lc pc).1
      have quiet := (A.protected_interval pv ev cv pc ce t vt (by have := lp.2.2; omega)).2
      exact False.elim (quiet (by have := lp.2.2; omega) ct)
    · omega

/-- A release-row strict record above the birth threshold and before a
known farther neighbor is itself a raw neighbor. Its last old stamp is the
actual date when it was adjacent to the original key. -/
theorem reconstruct {p w e v} (ae : A.AdjAt v p e) (pw : p<w) (we : w<e)
    (wr : A.Hit (A.parent p) w) (old : A.birth p < A.Ht (A.parent p) w) :
    A.AdjAt (A.Ht (A.parent p) w) p w := by
  let r := A.parent p
  let h := A.Ht r w
  have hrw : A.Ht r w = h := rfl
  have bp : A.birth p<h := old
  obtain ⟨pe,pv,ev,skip⟩ := ae
  have la := A.live pv; have le' := A.live ev; have lw := A.live wr
  obtain ⟨pr,kr,_,_⟩ := A.parentInfo la le' pe
  have vr : v<r := by dsimp only [r]; have := la.2.2; omega
  have wb := A.parentOld la le' pe lw
  have wv : A.Alive v w := ⟨lw.1,by have := la.2.1; omega,by have := lw.2.2; omega⟩
  have hv : h<v := A.cold_on_release ⟨pe,pv,ev,skip⟩ wv pw we
  have wh : A.Hit h w := A.stamp_hit (by change A.birth w<h; omega)
  have high : ∀ s, h<s → s≤v → A.Ht s w=h := by
    intro s hs sv
    have hi := A.monotone (x:=w) (by omega : s≤r)
    have lo := A.stamped wh hs
    omega
  have gap : ∀ s x, h≤s → s≤v → p<x → x<w → A.Alive s x → A.Ht s x<h := by
    intro s x hs sv px xw lx
    have ps : A.Alive s p := ⟨la.1,by omega,by have := la.2.2; omega⟩
    have rx := (A.parentInfo ps lx px).2.2.2
    have xr : A.Alive r x := ⟨lx.1,by have := lx.2.1; omega,rx⟩
    have recordLt := ((A.near_iff (A.deathNear kr) lw).mp wr) x xr xw
    have mo := A.monotone (x:=x) (by omega : s≤r)
    change A.Ht r x < h at recordLt
    omega
  have force : ∀ s, h<s → s≤v → A.Hit s p → h≤A.Ht s p := by
    intro s hs sv ps
    have ws : A.Alive s w := ⟨lw.1,by omega,by have := wv.2.2; omega⟩
    have held := high s hs sv
    by_cases hn : A.near s
    · apply Classical.byContradiction
      intro tooLow
      have reached : A.Hit s w := (A.near_iff hn ws).mpr (by
        intro x lx xw
        by_cases xp : x<p
        · have below := ((A.near_iff hn (A.live ps)).mp ps) x lx xp; omega
        · by_cases same : x=p
          · subst x; omega
          · have below := gap s x (by omega) sv (by omega) xw lx; omega)
      have contradicts := A.stamped reached (by omega : s<r)
      omega
    · have above := A.far_before hn ps ws pw; omega
  have climb : ∀ s, h<s → s≤v → h≤A.Ht s p → A.Hit h p := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro hs sv oldHigh
      have ps : A.Alive s p := ⟨la.1,by omega,by have := la.2.2; omega⟩
      let q := A.Ht s p
      have qs : q<s := A.clock ps
      have hq : h≤q := oldHigh
      have touched : A.Hit q p := A.stamp_hit (by change A.birth p<q; omega)
      by_cases eq : q=h
      · simpa [eq] using touched
      · exact ih q qs (by omega) (by omega) (force q (by omega) (by omega) touched)
  have ph := climb v hv (Nat.le_refl _) (force v hv (Nat.le_refl _) pv)
  change A.AdjAt h p w
  refine ⟨pw,ph,wh,?_⟩
  intro x px xw seen
  have lx := A.live seen
  have move := A.stamped seen (by omega : h<r)
  have ps := A.live ph
  have rx := (A.parentInfo ps lx px).2.2.2
  have xr : A.Alive r x := ⟨lx.1,by have := lx.2.1; omega,rx⟩
  have low := ((A.near_iff (A.deathNear kr) lw).mp wr) x xr xw
  change A.Ht r x<h at low
  omega

/-- Between two raw neighbors, every release-row contact is a raw neighbor.
Together with `neighbor_record`, this is the exact contiguous block theorem. -/
theorem neighbors_between {p c w e} (ac : A.Adj p c) (ae : A.Adj p e) (cw : c<w) (we : w<e)
    (hw : A.Hit (A.parent p) w) : A.Adj p w := by
  obtain ⟨t,ct⟩ := ac
  obtain ⟨v,ev⟩ := ae
  have rc := A.neighbor_record ct
  have info := A.parentInfo (A.live ct.2.1) (A.live ct.2.2.1) ct.1
  have above := ((A.near_iff (A.deathNear info.2.1) (A.live hw)).mp hw) c (A.live rc.1) cw
  exact ⟨_,A.reconstruct ev (by have := ct.1; omega) we hw (by have := rc.2; omega)⟩

/-- A pair of consecutive distinct neighbors of p occurs consecutively on
its true release scan, including the final pair. -/
theorem consecutive_release {p c z} (ac : A.Adj p c) (az : A.Adj p z) (cz : c<z)
    (consecutive : ∀ q, c<q → q<z → ¬A.Adj p q) : A.AdjAt (A.parent p) c z := by
  obtain ⟨v,ev⟩ := ac; obtain ⟨t,et⟩ := az
  refine ⟨cz,(A.neighbor_record ev).1,(A.neighbor_record et).1,?_⟩
  intro q cq qz hit
  exact consecutive q cq qz (A.neighbors_between ⟨_,ev⟩ ⟨_,et⟩ cq qz hit)

theorem exclusion {p b c z e} (pb:p<b) (bc:b<c) (cz:c<z) (ze:z<e)
    (pc:A.Adj p c) (pe:A.Adj p e) (bz:A.Adj b z) : False := by
  obtain ⟨t,ct⟩ := pc; obtain ⟨u,eu⟩ := pe; obtain ⟨v,zv⟩ := bz
  have pv := A.crossing_after ct zv pb bc cz
  have lp := A.live ct.2.1; have lc := A.live ct.2.2.1
  have bp := A.live zv.2.1; have lz := A.live zv.2.2.1
  have pcBirth := A.nesting lp lc ct.1
  have cv : A.Alive v c := ⟨lc.1,by have := lp.2; omega,by have := bp.2.2; omega⟩
  have zBirth := A.nesting cv lz cz
  have pu := A.live eu.2.1
  have zu : A.Alive u z := ⟨lz.1,by have := pu.2.1; omega,by have := pu.2.2; omega⟩
  by_cases vr : v<A.parent p
  · have no := (A.protected_interval eu.2.1 eu.2.2.1 zu (by omega) ze v
          (by have := pu.2.2; omega) (by omega)).2 vr
    exact no zv.2.2.1
  have cr := (A.neighbor_record ct).1
  have er := (A.neighbor_record eu).1
  by_cases eq : v=A.parent p
  · rw [← eq] at cr; exact zv.2.2.2 c bc cz cr
  have rp := (A.parentInfo lp lc ct.1).1
  have zr : A.Alive (A.parent p) z := ⟨lz.1,by have := lp.2; omega,by have := bp.2.2; omega⟩
  have cp := (A.parentInfo (A.live cr) (A.live er) (by omega)).1
  have no := (A.protected_interval cr er zr cz ze v (by omega) (by have := bp.2.2; omega)).2 (by have := bp.2.2; omega)
  exact no zv.2.2.1

end Arm
end DequeRawFan
