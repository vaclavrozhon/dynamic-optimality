import Geometry.Oscillator

/-! A static receiving stack prepared by actual fresh pushes and true FAR
probes. Each subsequent deletion removes its source, then scans the surviving
keys from the near end with an arbitrary cutoff no larger than that source's
old height. Genuine FAR probes may also occur during the deletion phase. -/
namespace DequeUnder
attribute [local instance] Classical.propDecidable

inductive Op where
  | idle
  | push (key : Nat)
  | near (cut : Int)
  | far (cut : Int)
  deriving DecidableEq, Repr

def LiveAt (birth : Nat → Nat) (x t : Nat) := birth x < t ∧ t ≤ x

def NearAt (op : Nat → Op) (birth : Nat → Nat) (before : Nat → Nat → Nat)
    (x t : Nat) : Prop := ∃ cut, op t = .near cut ∧ LiveAt birth x t ∧ t < x ∧
      cut < (before x t : Int) ∧
      ∀ y, LiveAt birth y t → t < y → y < x → before y t < before x t

def FarAt (op : Nat → Op) (birth : Nat → Nat) (before : Nat → Nat → Nat)
    (x t : Nat) : Prop := ∃ cut, op t = .far cut ∧ LiveAt birth x t ∧
      cut < (before x t : Int) ∧ ∀ y, LiveAt birth y t → x < y → before y t < before x t

def TouchAt (op : Nat → Op) (birth : Nat → Nat) (before : Nat → Nat → Nat)
    (x t : Nat) := NearAt op birth before x t ∨ FarAt op birth before x t

structure Arm where
  op : Nat → Op
  birth : Nat → Nat
  keys : Nat → List Nat
  before : Nat → Nat → Nat
  inventory : ∀ {x t}, x ∈ keys t ↔ LiveAt birth x t
  sorted : ∀ t, (keys t).Pairwise (· < ·)
  edit : ∀ t, match op t with
    | .push x => birth x = t ∧ t < x ∧ keys (t+1) = x :: keys t
    | .near cut => keys t = t :: keys (t+1) ∧ cut ≤ (before t t : Int)
    | .idle | .far _ => keys (t+1) = keys t
  static : ∀ {t b k x}, op t = .near k → op b = .push x → b<t
  initial : ∀ x, before x 0 = birth x
  update : ∀ x t, before x (t+1) =
    if TouchAt op birth before x t then t else before x t

namespace Arm
variable (A : Arm)

abbrev Live (x t : Nat) := LiveAt A.birth x t
abbrev Near (x t : Nat) := NearAt A.op A.birth A.before x t
abbrev Far (x t : Nat) := FarAt A.op A.birth A.before x t
abbrev Touch (x t : Nat) := TouchAt A.op A.birth A.before x t
noncomputable def hits (t : Nat) := (A.keys t).filter (fun x => decide (A.Touch x t))
@[simp] theorem mem_hits {x t : Nat} : x ∈ A.hits t ↔ A.Touch x t := by
  have live : A.Touch x t → A.Live x t := by
    rintro (⟨_,_,h,_⟩ | ⟨_,_,h,_⟩)
    · exact h
    · exact h
  simp [hits, and_iff_right_of_imp (A.inventory.mpr ∘ live)]

theorem touch_live {x t : Nat} : A.Touch x t → A.Live x t := by
  rintro (⟨_,_,h,_⟩ | ⟨_,_,h,_⟩)
  · exact h
  · exact h

theorem born_push {x : Nat} (real : A.birth x < x) : A.op (A.birth x) = .push x := by
  let b := A.birth x
  have before : x ∉ A.keys b := fun h => (Nat.lt_irrefl _) (A.inventory.mp h).1
  have after : x ∈ A.keys (b+1) := A.inventory.mpr ⟨by dsimp [b]; omega, by dsimp [b]; omega⟩
  have ed := A.edit b
  cases eq : A.op b with
  | push y =>
    simp only [eq] at ed
    rw [ed.2.2] at after
    obtain same | no := List.mem_cons.mp after
    · exact congrArg Op.push same.symm
    · exact False.elim (before no)
  | near cut =>
    simp only [eq] at ed
    exact False.elim (before (ed.1 ▸ List.mem_cons_of_mem _ after))
  | idle => simp only [eq] at ed; exact False.elim (before (ed ▸ after))
  | far cut => simp only [eq] at ed; exact False.elim (before (ed ▸ after))

theorem death_near {x : Nat} (real : A.birth x < x) : ∃cut, A.op x = .near cut := by
  have last : x ∈ A.keys x := A.inventory.mpr ⟨real,Nat.le_refl _⟩
  have gone : x ∉ A.keys (x+1) := by intro h; have := (A.inventory.mp h).2; omega
  have ed := A.edit x
  cases eq : A.op x with
  | near cut => exact ⟨cut,rfl⟩
  | push y =>
    simp only [eq] at ed
    exact False.elim (gone (ed.2.2 ▸ List.mem_cons_of_mem _ last))
  | idle => simp only [eq] at ed; exact False.elim (gone (ed ▸ last))
  | far cut => simp only [eq] at ed; exact False.elim (gone (ed ▸ last))

theorem near_source {t : Nat} {cut : Int} (h : A.op t = .near cut) : A.Live t t := by
  have e := A.edit t
  simp only [h] at e
  exact A.inventory.mp (e.1 ▸ List.mem_cons_self)

theorem push_min {t x y : Nat} (h : A.op t = .push x) (alive : A.Live y t) : x < y := by
  have ed := A.edit t
  simp only [h] at ed
  have order := A.sorted (t+1)
  rw [ed.2.2] at order
  exact (List.pairwise_cons.mp order).1 y (A.inventory.mpr alive)

theorem nesting {x y t : Nat} (hx : A.Live x t) (hy : A.Live y t) (lt : x<y) :
    A.birth y < A.birth x := by
  have bx := hx.1; have dx := hx.2; have byy := hy.1; have dy := hy.2
  have px := A.born_push (by omega : A.birth x<x)
  have py := A.born_push (by omega : A.birth y<y)
  apply Classical.byContradiction
  intro h
  have ne : A.birth x ≠ A.birth y := by
    intro eq; rw [eq,py] at px; cases px; omega
  have pos := A.push_min py (y:=x) ⟨by omega,by omega⟩
  omega

theorem far_live {x t : Nat} (h : A.Far x t) : A.birth x<t ∧ t<x := by
  obtain ⟨cut,op,live,_⟩ := h
  have le := live.2
  refine ⟨live.1,?_⟩
  apply Classical.byContradiction
  intro no
  have eq : t=x := by omega
  subst x
  obtain ⟨q,near⟩ := A.death_near live.1
  rw [near] at op
  contradiction

theorem height_bounds (x t : Nat) :
    A.birth x ≤ A.before x t ∧ A.before x t ≤ max (A.birth x) (t-1) := by
  induction t with
  | zero => simp [A.initial]
  | succ t ih =>
    rw [A.update]; split
    · next yes => have live := (A.touch_live yes).1; omega
    · omega

theorem birth_le (x t : Nat) : A.birth x ≤ A.before x t := (A.height_bounds x t).1

theorem fresh {x t : Nat} (h : A.Live x t) : A.before x t<t := by
  have := (A.height_bounds x t).2; have := h.1; omega

theorem height_mono {x t u : Nat} (le : t ≤ u) : A.before x t ≤ A.before x u := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [A.update]; split
    · next h => have := A.fresh (A.touch_live h); omega
    · exact ih

theorem stamped {x t u : Nat} (h : A.Touch x t) (lt : t<u) : t≤A.before x u := by
  have next : A.before x (t+1)=t := by rw [A.update, ite_eq_left h]
  exact next ▸ A.height_mono (x:=x) (t:=t+1) (u:=u) lt

/-- Last genuine FAR before t, with the physical birth date as the default. -/
noncomputable def latestFar (x : Nat) : Nat → Nat
  | 0 => A.birth x
  | t+1 => if A.Far x t then t else latestFar x t

theorem latest_bounds (x t : Nat) :
    A.birth x ≤ A.latestFar x t ∧ A.latestFar x t ≤ A.before x t := by
  induction t with
  | zero => simp [latestFar,A.initial]
  | succ t ih =>
    by_cases hit : A.Far x t
    · rw [latestFar,ite_eq_left hit,A.update,ite_eq_left (show A.Touch x t from Or.inr hit)]
      exact ⟨Nat.le_of_lt (A.far_live hit).1,Nat.le_refl _⟩
    · rw [latestFar,ite_eq_right hit]
      exact ⟨ih.1,Nat.le_trans ih.2 (A.height_mono (Nat.le_succ _))⟩

theorem latest_occurs {x t : Nat} (above : A.birth x < A.latestFar x t) :
    A.Far x (A.latestFar x t) := by
  induction t with
  | zero => simp [latestFar] at above
  | succ t ih =>
    by_cases hit : A.Far x t
    · simp [latestFar,hit]
    · simp only [latestFar,ite_eq_right hit] at above ⊢
      exact ih above

theorem latest_dominates {x f t : Nat} (hf : A.Far x f) (old : f<t) : f≤A.latestFar x t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hit : A.Far x t
    · simp only [latestFar,ite_eq_left hit]; omega
    · rw [latestFar,ite_eq_right hit]
      apply ih
      have ne : f ≠ t := fun eq => hit (eq ▸ hf)
      omega

/-- A nearer live key at least as high as the target's last FAR shadows its
entire height. Only a new genuine FAR of the target can break the relation. -/
theorem shadow {z x t : Nat} (hz : A.Live z t) (hx : A.Live x t) (zx : z<x) :
    A.latestFar x t ≤ A.before z t → A.before x t ≤ A.before z t := by
  induction t with
  | zero => have := hx.1; omega
  | succ t ih =>
    have bz := hz.1; have dz := hz.2; have bx := hx.1; have dx := hx.2
    have older := A.nesting hz hx zx
    have oldX : A.Live x t := ⟨by omega,by omega⟩
    have bound := A.fresh oldX
    by_cases far : A.Far x t
    · rw [latestFar,ite_eq_left far,A.update x t,ite_eq_left (show A.Touch x t from Or.inr far)]; exact id
    rw [latestFar,ite_eq_right far]
    by_cases bornZ : A.birth z=t
    · have sz := A.birth_le z (t+1); have sx := (A.height_bounds x (t+1)).2; omega
    have oldZ : A.Live z t := ⟨by omega,by omega⟩
    by_cases touchZ : A.Touch z t
    · rw [A.update z t,ite_eq_left touchZ]; have sx := (A.height_bounds x (t+1)).2; omega
    rw [A.update z t,ite_eq_right touchZ]
    intro le
    have sh := ih oldZ oldX le
    by_cases hitX : A.Touch x t
    · rcases hitX with hit | hit
      · obtain ⟨_,_,_,_,_,test⟩ := hit
        exact False.elim (Nat.not_lt_of_ge sh (test z oldZ (by omega) zx))
      · exact False.elim (far hit)
    · rwa [A.update x t,ite_eq_right hitX]

theorem intrinsic {x t : Nat} (hit : A.Near x t) {z : Nat} (hz : A.Live z t)
    (survives : t<z) (zx : z<x) : A.before z t < A.latestFar x t := by
  obtain ⟨_,_,alive,_,_,test⟩ := hit
  apply Nat.lt_of_not_ge
  intro barrier
  exact (Nat.not_lt_of_ge (A.shadow hz alive zx barrier)) (test z hz survives zx)

theorem qualifying_far {x t : Nat} (hit : A.Near x t) (cert : A.birth t < A.latestFar x t) :
    A.Far x (A.latestFar x t) ∧ A.latestFar x t < t := by
  obtain ⟨_,dir,alive,surv,_,_⟩ := hit
  have before := A.nesting (A.near_source dir) alive surv
  have bound := A.fresh alive
  have low := (A.latest_bounds x t).2
  exact ⟨A.latest_occurs (by omega),by omega⟩

end Arm
end DequeUnder

namespace DequeUnder
namespace Arm
open DequeSwitch DequeRelease
attribute [local instance] Classical.propDecidable
variable (A : Arm)

/-- Real near and far scans, with an entirely blocked row for a physical push
or idle. All stored old heights are nonnegative, so -1 clears the first key. -/
def fullRow (t : Nat) : Row :=
  match A.op t with
  | .near cut => ⟨.near,t,cut⟩
  | .far cut => ⟨.far,t,cut⟩
  | .idle | .push _ => ⟨.near,t,t⟩

def Earlier (s : Side) (y x : Nat) : Prop :=
  match s with | .near => y<x | .far => x<y

private def eligible (t y : Nat) : Prop := match A.op t with
  | .near _ => t<y
  | _ => True

private theorem eligible_of_survives {t y} (h : t<y) : A.eligible t y := by
  cases e : A.op t <;> simp [eligible,e,h]

theorem full_qualification {x t : Nat} (alive : A.Live x t) (keep : t<x) :
    A.Touch x t ↔ (A.fullRow t).bound < (A.before x t : Int) ∧
      ∀ y, A.Live y t → A.eligible t y → Earlier (A.fullRow t).side y x → A.before y t < A.before x t := by
  cases op : A.op t with
  | near cut =>
    simp [Touch, TouchAt, NearAt, FarAt, fullRow, op, alive, keep, Earlier,eligible]
  | far cut =>
    simp [Touch, TouchAt, NearAt, FarAt, fullRow, op, alive, Earlier,eligible]
  | idle | push _ =>
    have ht := A.fresh alive
    simp [Touch, TouchAt, NearAt, FarAt, fullRow, op, Earlier,show ¬(t : Int)<(A.before x t : Int) by omega]

private def token (t x : Nat) : Key := ⟨x,A.before x t⟩

/-- For fixed endpoint and pivot positions, these lists contain every
intermediate physical identity, hence preserve any blockers between marks. -/
private def leftIds (l x p : Nat) :=
  (A.keys p).filter (fun y => decide (l≤y ∧ y<x))
private def rightIds (x r p : Nat) :=
  (A.keys p).filter (fun y => decide (x<y ∧ y≤r))
private def intervalIds (l x r p : Nat) :=
  A.leftIds l x p ++ x :: A.rightIds x r p

private def window (l x r p t : Nat) : Window :=
  ⟨(A.leftIds l x p).map (A.token t),A.token t x,
    ((A.rightIds x r p).map (A.token t)).reverse⟩

private theorem window_keys (l x r p t : Nat) :
    (A.window l x r p t).keys = (A.intervalIds l x r p).map (A.token t) := by
  simp [window,Window.keys,intervalIds]

private theorem interval_mem {l x r p y : Nat} (lx : l<x) (xr : x<r) (xp : A.Live x p) :
    y∈A.intervalIds l x r p ↔ A.Live y p ∧ l≤y ∧ y≤r := by
  simp only [intervalIds,leftIds,rightIds,List.mem_append,List.mem_cons,List.mem_filter,
    decide_eq_true_eq,A.inventory]
  constructor
  · rintro (⟨live,lo,hi⟩ | eq | ⟨live,lo,hi⟩)
    · exact ⟨live,lo,by omega⟩
    · subst y; exact ⟨xp,by omega,by omega⟩
    · exact ⟨live,by omega,hi⟩
  · rintro ⟨live,lo,hi⟩
    rcases Nat.lt_trichotomy y x with lt | eq | gt
    · exact Or.inl ⟨live,lo,lt⟩
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr ⟨live,gt,hi⟩)

private theorem interval_ordered (l x r p : Nat) :
    (A.intervalIds l x r p).Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨List.Pairwise.filter _ (A.sorted p),List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ (A.sorted p)⟩,?_⟩
  · intro b hb
    exact (of_decide_eq_true (List.mem_filter.mp hb).2).1
  · intro a ha b hb
    have lt : a<x := (of_decide_eq_true (List.mem_filter.mp ha).2).2
    rcases List.mem_cons.mp hb with eq | hr
    · omega
    · have gt : x<b := (of_decide_eq_true (List.mem_filter.mp hr).2).1
      omega

private theorem stable_lives {l y p t : Nat} (lp : A.Live l p) (pt : p≤t) (tl : t≤l) (ly : l≤y) :
    A.Live y p ↔ A.Live y t := by
  have born := lp.1
  have lt : A.Live l t := ⟨by omega,tl⟩
  constructor
  · intro hy; exact ⟨by have := hy.1; omega,by omega⟩
  · intro hy
    by_cases eq : l=y
    · exact eq ▸ lp
    have old := A.nesting lt hy (by omega : l<y)
    exact ⟨by omega,by omega⟩

private def outside (s : Side) (l r y : Nat) : Prop :=
  match s with | .near => y<l | .far => r<y

private noncomputable def entering (l r t : Nat) : Int :=
  let row := A.fullRow t
  let front := (A.keys t).filter (fun y=>decide (A.eligible t y ∧ outside row.side l r y))
  exitBound row.bound (front.map (A.token t))

private noncomputable def localRow (l r t : Nat) : Row := {A.fullRow t with bound := A.entering l r t}

private theorem entering_iff {l r t y : Nat} :
    A.entering l r t < (A.before y t : Int) ↔
      (A.fullRow t).bound < (A.before y t : Int) ∧
      ∀ z, A.Live z t → A.eligible t z → outside (A.fullRow t).side l r z → A.before z t < A.before y t := by
  rw [entering,threshold_qualification]
  apply and_congr_right
  intro _
  constructor
  · intro h z live eligible outside
    have mem : A.token t z ∈ ((A.keys t).filter (fun w=>decide (A.eligible t w ∧ Arm.outside (A.fullRow t).side l r w))).map (A.token t) :=
      List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨A.inventory.mpr live,decide_eq_true ⟨eligible,outside⟩⟩,rfl⟩
    have bound := h _ mem
    change (A.before z t : Int) < _ at bound
    omega
  · intro h k hk
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk
    obtain ⟨existsZ,inside⟩ := List.mem_filter.mp hz
    obtain ⟨ok,out⟩ := of_decide_eq_true inside
    have v := h z (A.inventory.mp existsZ) ok out
    change (A.before z t : Int) < _
    omega

private theorem local_qualification {l x r p t y : Nat} (lx : l<x) (xr : x<r)
    (lp : A.Live l p) (xp : A.Live x p) (pt : p≤t) (tl : t<l)
    (mem : y∈A.intervalIds l x r p) :
    A.Touch y t ↔ (A.localRow l r t).bound < (A.before y t : Int) ∧
      ∀ z∈A.intervalIds l x r p, Earlier (A.localRow l r t).side z y → A.before z t < A.before y t := by
  have im {z} := A.interval_mem (y:=z) lx xr xp
  obtain ⟨yp,ly,yr⟩ := im.mp mem
  have yt := (A.stable_lives lp pt (Nat.le_of_lt tl) ly).mp yp
  change A.Touch y t ↔ A.entering l r t < _ ∧ ∀ z ∈ _, Earlier (A.fullRow t).side z y → _
  rw [A.full_qualification yt (by omega),A.entering_iff]
  constructor
  · rintro ⟨b,yes⟩
    refine ⟨⟨b,?_⟩,?_⟩
    · intro z live eligible out
      apply yes z live eligible
      cases dir : (A.fullRow t).side <;> simp [outside,Earlier,dir] at * <;> omega
    · intro z hz early
      obtain ⟨zp,lz,_⟩ := im.mp hz
      exact yes z ((A.stable_lives lp pt (Nat.le_of_lt tl) lz).mp zp) (A.eligible_of_survives (by omega)) early
  · rintro ⟨⟨b,out⟩,inside⟩
    refine ⟨b,?_⟩
    intro z live eligible early
    by_cases contained : l≤z ∧ z≤r
    · exact inside z (im.mpr ⟨(A.stable_lives lp pt (Nat.le_of_lt tl) contained.1).mpr live,contained⟩) early
    · apply out z live eligible
      cases dir : (A.fullRow t).side <;> simp [outside,Earlier,dir] at * <;> omega

private theorem earlier_asymm {s : Side} {i j : Nat} :
    Earlier s i j → ¬ Earlier s j i := by
  cases s <;> simp [Earlier] <;> omega

/-- Pointwise strict records on a sorted scan define the literal recursive
paint. Advancing by a key uses its *old* height as the scan threshold. -/
private theorem paint_records (t : Nat) (s : Side) (ids : List Nat) (b : Int)
    (ordered : ids.Pairwise (Earlier s))
    (test : ∀ y∈ids, A.Touch y t ↔ b < (A.before y t : Int) ∧
      ∀ z∈ids, Earlier s z y → A.before z t < A.before y t) :
    paint t b (ids.map (A.token t)) = ids.map (A.token (t+1)) := by
  induction ids generalizing b with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp ordered
    have firstTest : A.Touch i t ↔ b < (A.before i t : Int) := by
      rw [test i List.mem_cons_self]
      refine and_iff_left ?_
      intro z hz zi
      rcases List.mem_cons.mp hz with same | member
      · subst z; exact False.elim (earlier_asymm zi zi)
      · exact False.elim (earlier_asymm (first z member) zi)
    have tailTest (y : Nat) (hy : y∈rest) :
        A.Touch y t ↔ max b (A.before i t : Int) < (A.before y t : Int) ∧
          ∀ z∈rest, Earlier s z y → A.before z t < A.before y t := by
      rw [test y (List.mem_cons_of_mem _ hy),Int.max_lt]
      constructor
      · rintro ⟨cut,all⟩
        exact ⟨⟨cut,by exact_mod_cast all i List.mem_cons_self (first y hy)⟩,
          fun z hz zz=>all z (List.mem_cons_of_mem _ hz) zz⟩
      · rintro ⟨⟨cut,lower⟩,all⟩
        refine ⟨cut,?_⟩
        intro z hz zz
        rcases List.mem_cons.mp hz with eq | member
        · subst z; omega
        · exact all z member zz
    have tailEq :=  ih _ sorted tailTest
    simp only [List.map_cons,paint]
    change (if b < (A.before i t : Int) then _ else _) = _
    by_cases hit : b<(A.before i t : Int)
    · rw [ite_eq_left hit,Int.max_eq_right (Int.le_of_lt hit)] at *
      have ht := A.update i t
      rw [ite_eq_left (firstTest.mpr hit)] at ht
      simp [token,ht] at tailEq ⊢; exact tailEq
    · rw [ite_eq_right hit,Int.max_eq_left (Int.not_lt.mp hit)] at *
      have ht := A.update i t
      rw [ite_eq_right (fun u=>hit (firstTest.mp u))] at ht
      simp [token,ht] at tailEq ⊢; exact tailEq

end Arm
end DequeUnder

namespace DequeUnder
namespace Arm
open DequeSwitch DequeRelease DequeOscillator
attribute [local instance] Classical.propDecidable
variable (A : Arm)

private theorem local_stamp (l r t : Nat) : (A.localRow l r t).stamp = (t : Int) := by
  cases h : A.op t <;> simp [localRow,fullRow,h]

private theorem split_injective {w v : Window} (keys : w.keys=v.keys)
    (len : w.left.length=v.left.length) : w=v := by
  obtain ⟨l,x,r⟩ := w; obtain ⟨l',x',r'⟩ := v
  obtain ⟨eqL,eqXR⟩ := List.append_inj keys len
  obtain ⟨eqX,eqR⟩ := List.cons.inj eqXR
  have eqR' : r=r' := by simpa using congrArg List.reverse eqR
  change l=l' at eqL
  change x=x' at eqX
  subst l'; subst x'; subst r'; rfl

private theorem paint_length (s b : Int) (xs : List Key) : (paint s b xs).length=xs.length := by
  simpa using congrArg List.length (paint_ids s b xs)

private theorem step_left_length (w : Window) (row : Row) : (step w row).left.length=w.left.length := by
  obtain ⟨dir,s,b⟩ := row
  cases dir with
  | near => exact paint_length _ _ _
  | far =>
    change ((paint _ _ w.left.reverse).reverse).length = w.left.length
    simp [paint_length]

private theorem window_step {l x r p t : Nat} (lx : l<x) (xr : x<r)
    (lp : A.Live l p) (xp : A.Live x p) (pt : p≤t) (tl : t<l) :
    step (A.window l x r p t) (A.localRow l r t) = A.window l x r p (t+1) := by
  apply split_injective
  · rw [step_keys,A.window_keys,A.window_keys]
    have order := A.interval_ordered l x r p
    have qual := @A.local_qualification l x r p t
    cases side : (A.localRow l r t).side with
    | near =>
      rw [A.local_stamp]
      apply A.paint_records _ .near _ _ order
      intro y hy
      simpa [side] using qual lx xr lp xp pt tl hy
    | far =>
      rw [A.local_stamp,← List.map_reverse]
      have flip : (A.intervalIds l x r p).reverse.Pairwise (Earlier .far) :=
        List.pairwise_reverse.mpr order
      have scanned := A.paint_records t .far _ (A.localRow l r t).bound flip (by
        intro y hy
        have q := qual lx xr lp xp pt tl (List.mem_reverse.mp hy)
        simpa only [side,List.mem_reverse] using q)
      simpa using congrArg List.reverse scanned
  · rw [step_left_length]; simp [window]

private theorem window_fresh {l x r p t : Nat} (lx : l<x) (xr : x<r)
    (lp : A.Live l p) (xp : A.Live x p) (pt : p≤t) (tl : t≤l) :
    Fresh (A.window l x r p t) (A.localRow l r t) := by
  intro k hk
  rw [A.window_keys] at hk
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
  obtain ⟨old,lo,_⟩ := (A.interval_mem lx xr xp).mp hy
  have bound := A.fresh ((A.stable_lives lp pt tl lo).mp old)
  rw [A.local_stamp]
  change (A.before y t : Int) < (t : Int); omega

private theorem painted_flanks (w : Window) (row : Row) (fresh : Fresh w row) :
    (leftHit w row ↔ Holds row.stamp (step w row).left) ∧
    (rightHit w row ↔ Holds row.stamp (step w row).right) := by
  obtain ⟨dir,s,b⟩ := row
  have ll : Below s w.left := fun k hk => fresh k (List.mem_append_left _ hk)
  have rr : Below s w.right := by
    intro k hk
    apply fresh k
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_reverse.mpr hk))
  have lrev : Below s w.left.reverse := by simpa [Below] using ll
  have rrev : Below s w.right.reverse := by simpa [Below] using rr
  cases dir with
  | near =>
    refine ⟨clears_iff_painted _ _ _ ll,?_⟩
    change Clears _ w.right.reverse ↔ Holds s (paint s _ w.right.reverse).reverse
    simpa [Holds,Window.flip] using (clears_iff_painted s (max (exitBound b w.left) w.pivot.height) w.right.reverse rrev)
  | far =>
    refine ⟨?_,clears_iff_painted _ _ _ rr⟩
    change Clears _ w.left.reverse ↔ Holds s (paint s _ w.left.reverse).reverse
    simpa [Holds,Window.flip] using (clears_iff_painted s (max (exitBound b w.right) w.pivot.height) w.left.reverse lrev)

/-- The actual time-indexed interval between two permanent flank keys.
Both true near and true FAR records are transported, with reverse reflection
for a projected FAR at the distinguished pivot. -/
noncomputable def allView {l x r p f : Nat} (lx : l<x) (xr : x<r) (pf : p≤f)
    (bl : A.birth l<p) (fl : f<l) (bx : A.birth x<p) (_fx : f<x)
    (br : A.birth r<p) (_fr : f<r) :
    DequeOscillator.View A.Far l x r p f A.Touch := by
  let w := A.window l x r p
  let row := A.localRow l r
  have lp : A.Live l p := ⟨bl,by omega⟩
  have xp : A.Live x p := ⟨bx,by omega⟩
  have rp : A.Live r p := ⟨br,by omega⟩
  have step' (t : Nat) (lo : p≤t) (hi : t≤f) : step (w t) (row t)=w (t+1) :=
    A.window_step lx xr lp xp lo (by omega)
  have fresh' (t : Nat) (lo : p≤t) (hi : t≤f) : Fresh (w t) (row t) :=
    A.window_fresh lx xr lp xp lo (by omega)
  have leftMem : l ∈ A.leftIds l x p := by simp [leftIds,A.inventory,lp,lx]
  have rightMem : r ∈ A.rightIds x r p := by simp [rightIds,A.inventory,rp,xr]
  have newStamp {y t : Nat} (h : A.Touch y t) : (A.token (t+1) y).height = (row t).stamp := by
    change (A.before y (t+1) : Int) = (A.localRow l r t).stamp
    rw [A.update,ite_eq_left h,A.local_stamp]
  refine ⟨w,row,step',fresh',?_,?_,?_,?_⟩
  · intro t lo hi hit
    apply ((painted_flanks _ _ (fresh' t lo hi)).1).mpr
    rw [step' t lo hi]
    exact ⟨_,List.mem_map.mpr ⟨l,leftMem,rfl⟩,Int.le_of_eq (newStamp hit).symm⟩
  · intro t lo hi hit
    apply ((painted_flanks _ _ (fresh' t lo hi)).2).mpr
    rw [step' t lo hi]
    exact ⟨_,List.mem_reverse.mpr (List.mem_map.mpr ⟨r,rightMem,rfl⟩),Int.le_of_eq (newStamp hit).symm⟩
  · intro t lo hi hit
    apply (pivotHit_iff_painted _ _ (fresh' t lo hi)).mpr
    rw [step' t lo hi]
    exact newStamp hit
  · intro t lo hi pair
    obtain ⟨side,pivot⟩ := pair
    have updated := (pivotHit_iff_painted _ _ (fresh' t lo hi)).mp pivot
    rw [step' t lo hi] at updated
    change (A.before x (t+1) : Int) = (A.localRow l r t).stamp at updated
    rw [A.local_stamp] at updated
    have touch : A.Touch x t := by
      apply Classical.byContradiction; intro miss
      rw [A.update,ite_eq_right miss] at updated
      have low := A.fresh ((A.stable_lives lp lo (by omega : t≤l) (by omega : l≤x)).mp xp)
      omega
    rcases touch with near | far
    · change (A.localRow l r t).side=.far at side
      obtain ⟨cut,op,_⟩ := near
      simp [localRow,fullRow,op] at side
    · exact far

/-- The literal physical arm provides all obligations of the oscillator calendar. -/
noncomputable def calendar : DequeOscillator.Calendar where
  birth := A.birth
  death := id
  source := id
  before x t := if x=t then 0 else A.before x t
  touch := A.Touch
  far := A.Far
  deathUnique := id
  farTouch h := Or.inr h
  farLive := A.far_live
  stampPersists := by
    intro x t u h lt alive
    change u < x at alive
    simp [show x≠u by omega,A.stamped h lt]
  stackNesting bx dx byy dy xy := A.nesting ⟨bx,dx⟩ ⟨byy,dy⟩ xy
  project lx xr pf bl fl bx fx br fr := by
    let v := A.allView lx xr pf bl fl bx fx br fr
    exact ⟨⟨v.state,v.row,v.nextState,v.fresh,
      fun t a b h=>v.leftMark t a b (Or.inr h),fun t a b h=>v.rightMark t a b (Or.inr h),
      fun t a b h=>v.pivotMark t a b (Or.inr h),v.reflectFar⟩⟩

/-- The source-birth condition is required only for selected structural sites.
The actual under-threshold scan still qualifies intrinsically against every
surviving nearer key. Its removed source has effective test height zero. -/
noncomputable def entry {x t : Nat} (hit : A.Near x t) (born : A.birth t<A.latestFar x t) :
    DequeOscillator.Entry A.calendar where
  row := t
  date := A.latestFar x t
  key := x
  dateBefore := (A.qualifying_far hit born).2
  sourceBirth := born
  sourceDeath := rfl
  targetSurvives := by obtain ⟨_,_,_,surv,_⟩ := hit; exact surv
  farMark := (A.qualifying_far hit born).1
  nearMark := Or.inl hit
  latest := A.latest_dominates
  qualifies := by
    intro z bz alive lt
    change t≤z at alive
    change (if z=t then 0 else A.before z t)<A.latestFar x t
    by_cases eq : z=t
    · simp [eq]; omega
    · rw [ite_eq_right eq]
      exact A.intrinsic hit ⟨bz,alive⟩ (by omega) lt

theorem real_before {x t} (h : t<x) : A.calendar.before x t=A.before x t := by
  change (if x=t then 0 else _) = _
  simp [show x≠t by omega]

end Arm
end DequeUnder

namespace DequeUnder.Arm
open DequeSwitch DequeRelease
variable (A : Arm)

/-- Physical heights in ordinary, near-to-far stack order. -/
def profile (t : Nat) : List Int := (A.keys t).map (fun x=>(A.before x t : Int))

/-- The old inventory, with exactly this row's contacts painted, immediately
before any source is popped or fresh key inserted. -/
def painted (t : Nat) : List Int := (A.keys t).map (fun x=>(A.before x (t+1) : Int))

theorem profile_fresh {v : Int} {t : Nat} (mem : v∈A.profile t) : v < (t:Int) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have := A.fresh (A.inventory.mp hx)
  omega

theorem profile_nonnegative {v : Int} {t : Nat} (mem : v∈A.profile t) : 0≤v := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  omega

private theorem farTokens {t : Nat} {cut : Int} (far : A.op t=.far cut) :
    paint t cut ((A.keys t).reverse.map (A.token t)) =
      (A.keys t).reverse.map (A.token (t+1)) := by
  apply A.paint_records t .far _ _ (List.pairwise_reverse.mpr (A.sorted t))
  intro y hy
  have yl := A.inventory.mp (List.mem_reverse.mp hy)
  simp [Touch,TouchAt,NearAt,FarAt,far,yl,A.inventory,Earlier]

theorem far_painted {t : Nat} {cut : Int} (far : A.op t=.far cut) :
    (DequeHeights.scanFrom t cut (A.profile t).reverse).reverse=A.painted t := by
  have eq := congrArg (List.map Key.height) (A.farTokens far)
  rw [paint_heights] at eq
  simpa [profile,painted,token,List.map_map,Function.comp_def] using congrArg List.reverse eq

theorem near_painted {t : Nat} {cut : Int} (near : A.op t=.near cut) :
    DequeHeights.scanFrom t cut (A.profile t).tail=A.profile (t+1) := by
  have edit := A.edit t
  simp only [near] at edit
  have member (y : Nat) : y∈A.keys (t+1) ↔ A.Live y t ∧ t<y := by
    constructor
    · intro m
      have lo := (A.inventory.mp m).2
      exact ⟨A.inventory.mp (edit.1 ▸ List.mem_cons_of_mem _ m),by omega⟩
    · rintro ⟨old,gt⟩
      have prev := A.inventory.mpr old
      rw [edit.1] at prev
      exact (List.mem_cons.mp prev).resolve_left (by omega)
  have painted := A.paint_records t .near (A.keys (t+1)) cut (A.sorted _) (by
    intro y hy
    obtain ⟨yl,gt⟩ := (member y).mp hy
    simp [Touch,TouchAt,NearAt,FarAt,near,yl,gt,member,Earlier])
  have eq := congrArg (List.map Key.height) painted
  rw [paint_heights] at eq
  simpa [profile,edit.1,token,List.map_map,Function.comp_def] using eq

theorem source_stale {t : Nat} {cut : Int} (near : A.op t=.near cut) : A.before t (t+1)<t := by
  have no : ¬A.Touch t t := by simp [Touch,TouchAt,NearAt,FarAt,near]
  rw [A.update,ite_eq_right no]
  exact A.fresh (A.near_source near)

theorem quiet_painted {t : Nat} (quiet : ∀x, ¬A.Touch x t) : A.painted t=A.profile t := by
  apply List.map_congr_left
  intro x _
  rw [A.update,ite_eq_right (quiet x)]

theorem painted_contacts (t : Nat) : (A.painted t).count (t:Int)=(A.hits t).length := by
  classical
  have one {x} (mem : x ∈ A.keys t) : ((A.before x (t+1) : Int) = (t:Int)) ↔ A.Touch x t := by
    have := A.fresh (A.inventory.mp mem)
    rw [A.update]; split <;> simp_all <;> omega
  unfold painted hits
  generalize listEq : A.keys t = ks
  have all : ∀ x∈ks, ((A.before x (t+1) : Int) = (t:Int)) ↔ A.Touch x t :=
    fun _ hx=>one (listEq ▸ hx)
  clear listEq
  induction ks with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun z hz=>all z (List.mem_cons_of_mem _ hz))
    have head := all x List.mem_cons_self
    by_cases touch : A.Touch x t <;> simp_all

end DequeUnder.Arm
