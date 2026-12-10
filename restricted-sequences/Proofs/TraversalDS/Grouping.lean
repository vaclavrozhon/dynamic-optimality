module
public import TraversalDS.Formations

/-! Classify a symbol by its earlier and later appearances across a
monotone grouping of the physical columns. Restriction to a middle
group suppresses two letters of the forbidden formation. -/
@[expose] public section
namespace TraversalDS.Matrix
open Classical Finset
noncomputable section
variable {β : Type} [LinearOrder β] {M : Matrix β}

structure Grouping (M : Matrix β) where
  labels : Finset Nat
  group : β→Nat
  covers : ∀c∈M.cols,group c∈labels
  monotone : Monotone group

namespace Grouping
variable (Q : Grouping M)

def band (i : Nat) : Finset β := M.cols.filter (fun c=>Q.group c=i)
def seen (i : Nat) : Finset Int :=
  M.names.filter (fun x=>∃c∈Q.band i,M.hit x c)
def BeforeGroup (i : Nat) (x : Int) := ∃c∈M.cols,Q.group c < i ∧ M.hit x c
def AfterGroup (i : Nat) (x : Int) := ∃c∈M.cols,i<Q.group c ∧ M.hit x c

def locals (i : Nat) := (Q.seen i).filter (fun x=>¬Q.BeforeGroup i x ∧ ¬Q.AfterGroup i x)
def starts (i : Nat) := (Q.seen i).filter (fun x=>¬Q.BeforeGroup i x ∧ Q.AfterGroup i x)
def ends (i : Nat) := (Q.seen i).filter (fun x=>Q.BeforeGroup i x ∧ ¬Q.AfterGroup i x)
def mids (i : Nat) := (Q.seen i).filter (fun x=>Q.BeforeGroup i x ∧ Q.AfterGroup i x)
def globalNames := M.names.filter (fun x=>∃c∈M.cols,∃d∈M.cols,Q.group c<Q.group d ∧ M.hit x c ∧ M.hit x d)

def on (names : Finset Int) (i : Nat) := M.restrict names (Q.band i)
def coarse : Matrix Nat := ⟨Q.globalNames,Q.labels,fun x i=>x∈Q.seen i⟩

@[simp] theorem mem_band {i c} : c∈Q.band i ↔ c∈M.cols ∧ Q.group c=i := by simp [band]
@[simp] theorem mem_seen {i x} : x∈Q.seen i ↔ x∈M.names ∧ ∃c∈M.cols,Q.group c=i ∧ M.hit x c := by
  simp [seen];aesop
@[simp] theorem mem_locals {i x} : x∈Q.locals i ↔ x∈Q.seen i ∧ ¬Q.BeforeGroup i x ∧ ¬Q.AfterGroup i x := by simp [locals]
@[simp] theorem mem_starts {i x} : x∈Q.starts i ↔ x∈Q.seen i ∧ ¬Q.BeforeGroup i x ∧ Q.AfterGroup i x := by simp [starts]
@[simp] theorem mem_ends {i x} : x∈Q.ends i ↔ x∈Q.seen i ∧ Q.BeforeGroup i x ∧ ¬Q.AfterGroup i x := by simp [ends]
@[simp] theorem mem_mids {i x} : x∈Q.mids i ↔ x∈Q.seen i ∧ Q.BeforeGroup i x ∧ Q.AfterGroup i x := by simp [mids]

theorem in_names (i : Nat) : Q.seen i⊆M.names := fun _ m=>(Q.mem_seen.mp m).1
theorem local_sub (i : Nat) : Q.locals i⊆M.names := fun _ m=>Q.in_names i (Q.mem_locals.mp m).1

theorem seenAfter {i x} (seen : x∈Q.seen i) (after : Q.AfterGroup i x) : x∈Q.globalNames := by
  obtain ⟨xn,c,cm,cg,ch⟩ := Q.mem_seen.mp seen
  obtain ⟨d,dm,dg,dh⟩ := after
  exact Finset.mem_filter.mpr ⟨xn,c,cm,d,dm,by omega,ch,dh⟩

theorem seenBefore {i x} (seen : x∈Q.seen i) (before : Q.BeforeGroup i x) : x∈Q.globalNames := by
  obtain ⟨xn,d,dm,dg,dh⟩ := Q.mem_seen.mp seen
  obtain ⟨c,cm,cg,ch⟩ := before
  exact Finset.mem_filter.mpr ⟨xn,c,cm,d,dm,by omega,ch,dh⟩

theorem start_global (i : Nat) : Q.starts i⊆Q.globalNames :=
  fun _ m=>Q.seenAfter (Q.mem_starts.mp m).1 (Q.mem_starts.mp m).2.2
theorem end_global (i : Nat) : Q.ends i⊆Q.globalNames :=
  fun _ m=>Q.seenBefore (Q.mem_ends.mp m).1 (Q.mem_ends.mp m).2.1
theorem mid_global (i : Nat) : Q.mids i⊆Q.globalNames :=
  fun _ m=>Q.seenBefore (Q.mem_mids.mp m).1 (Q.mem_mids.mp m).2.1
theorem global_sub : Q.globalNames⊆M.names := Finset.filter_subset _ _

theorem local_unique {i j x} (p : x∈Q.locals i) (q : x∈Q.locals j) : i=j := by
  obtain ⟨_,older,also⟩ := Q.mem_locals.mp p
  obtain ⟨_,c,m,val,hit⟩ := Q.mem_seen.mp (Q.mem_locals.mp q).1
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim (also ⟨c,m,by omega,hit⟩)
  · exact eq
  · exact False.elim (older ⟨c,m,by omega,hit⟩)

theorem start_unique {i j x} (p : x∈Q.starts i) (q : x∈Q.starts j) : i=j := by
  obtain ⟨se,older,_⟩ := Q.mem_starts.mp p
  obtain ⟨te,newer,_⟩ := Q.mem_starts.mp q
  obtain ⟨_,c,cm,cg,ch⟩ := Q.mem_seen.mp se
  obtain ⟨_,d,dm,dg,dh⟩ := Q.mem_seen.mp te
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim (newer ⟨c,cm,by omega,ch⟩)
  · exact eq
  · exact False.elim (older ⟨d,dm,by omega,dh⟩)

theorem end_unique {i j x} (p : x∈Q.ends i) (q : x∈Q.ends j) : i=j := by
  obtain ⟨se,_,later⟩ := Q.mem_ends.mp p
  obtain ⟨te,_,other⟩ := Q.mem_ends.mp q
  obtain ⟨_,c,cm,cg,ch⟩ := Q.mem_seen.mp se
  obtain ⟨_,d,dm,dg,dh⟩ := Q.mem_seen.mp te
  rcases lt_trichotomy i j with lt|eq|lt
  · exact False.elim (later ⟨d,dm,by omega,dh⟩)
  · exact eq
  · exact False.elim (other ⟨c,cm,by omega,ch⟩)

theorem local_not_global {i x} (p : x∈Q.locals i) : x∉Q.globalNames := by
  obtain ⟨_,before,after⟩ := Q.mem_locals.mp p
  intro g;obtain ⟨_,c,cm,d,dm,lt,ch,dh⟩ := Finset.mem_filter.mp g
  by_cases h : Q.group c < i
  · exact before ⟨c,cm,h,ch⟩
  · exact after ⟨d,dm,by omega,dh⟩

theorem safe_local {k : Nat} (safe : M.Safe k) (i : Nat) :
    (Q.on (Q.locals i) i).Safe k := M.safe_restrict safe (Q.local_sub i) (Finset.filter_subset _ _)

theorem lift_word {S : Finset Int} {i x y} {w : List (β×β)} (sub : S⊆M.names)
    (hw : (Q.on S i).Word x y w) : M.Word x y w := by
  refine ⟨hw.1,?_⟩
  intro p mp
  obtain ⟨⟨xm,xc,xh⟩,⟨ym,yc,yh⟩⟩ := hw.2 p mp
  exact ⟨⟨sub xm,(Q.mem_band.mp xc).1,xh⟩,⟨sub ym,(Q.mem_band.mp yc).1,yh⟩⟩

private theorem pair_bands {S : Finset Int} {i x y} {w : List (β×β)} (hw : (Q.on S i).Word x y w)
    {p} (m : p∈w) : Q.group p.1=i ∧ Q.group p.2=i := by
  obtain ⟨⟨_,a,_⟩,⟨_,b,_⟩⟩ := hw.2 p m
  exact ⟨(Q.mem_band.mp a).2,(Q.mem_band.mp b).2⟩

private theorem following {S : Finset Int} {i x y} {w : List (β×β)} (hw : (Q.on S i).Word x y w)
    (xm : x∈M.names) (ym : y∈M.names) (ax : Q.AfterGroup i x) (ay : Q.AfterGroup i y) :
    ∃p,M.Word x y [p] ∧ ∀a∈w,Before a p := by
  obtain ⟨c,cm,cg,ch⟩ := ax
  obtain ⟨d,dm,dg,dh⟩ := ay
  refine ⟨(c,d),⟨by simp,?_⟩,?_⟩
  · intro p mp;obtain rfl := List.mem_singleton.mp mp
    exact ⟨⟨xm,cm,ch⟩,⟨ym,dm,dh⟩⟩
  · rintro ⟨a,b⟩ m
    obtain ⟨ag,bg⟩ := Q.pair_bands hw m
    change Q.group a=i at ag;change Q.group b=i at bg
    apply before_iff.mpr
    exact ⟨lt_of_not_ge (fun h=>by have := Q.monotone h;omega),
      lt_of_not_ge (fun h=>by have := Q.monotone h;omega),
      lt_of_not_ge (fun h=>by have := Q.monotone h;omega),
      lt_of_not_ge (fun h=>by have := Q.monotone h;omega)⟩

private theorem preceding {S : Finset Int} {i x y} {w : List (β×β)} (hw : (Q.on S i).Word x y w)
    (xm : x∈M.names) (ym : y∈M.names) (ax : Q.BeforeGroup i x) (ay : Q.BeforeGroup i y) :
    ∃p,M.Word x y [p] ∧ ∀a∈w,Before p a := by
  obtain ⟨c,cm,cg,ch⟩ := ax
  obtain ⟨d,dm,dg,dh⟩ := ay
  refine ⟨(c,d),⟨by simp,?_⟩,?_⟩
  · intro p mp;obtain rfl := List.mem_singleton.mp mp
    exact ⟨⟨xm,cm,ch⟩,⟨ym,dm,dh⟩⟩
  · rintro ⟨a,b⟩ m
    obtain ⟨ag,bg⟩ := Q.pair_bands hw m
    change Q.group a=i at ag;change Q.group b=i at bg
    apply before_iff.mpr
    exact ⟨lt_of_not_ge (fun h=>by have := Q.monotone h;omega),
      lt_of_not_ge (fun h=>by have := Q.monotone h;omega),
      lt_of_not_ge (fun h=>by have := Q.monotone h;omega),
      lt_of_not_ge (fun h=>by have := Q.monotone h;omega)⟩

private theorem join {x y : Int} {u v : List (β×β)} (hu : M.Word x y u) (hv : M.Word x y v)
    (between : ∀a∈u,∀b∈v,Before a b) : M.Word x y (u++v) := by
  refine ⟨List.pairwise_append.mpr ⟨hu.1,hv.1,between⟩,?_⟩
  intro a m;exact (List.mem_append.mp m).elim (hu.2 a) (hv.2 a)

theorem safe_start {k : Nat} (safe : M.Safe (k+1)) (kp : 0<k) (i : Nat) :
    (Q.on (Q.starts i) i).Safe k := by
  intro x y ne w hw
  cases w with
  | nil => exact kp
  | cons a tail =>
    obtain ⟨⟨xm,_,_⟩,⟨ym,_,_⟩⟩ := hw.2 a List.mem_cons_self
    have sub : Q.starts i⊆M.names := fun _ m=>Q.global_sub (Q.start_global i m)
    obtain ⟨p,wp,later⟩ := Q.following hw (sub xm) (sub ym) (Q.mem_starts.mp xm).2.2 (Q.mem_starts.mp ym).2.2
    have all := join (Q.lift_word sub hw) wp (fun z m u h=>(List.mem_singleton.mp h) ▸ later z m)
    have cost := safe x y ne _ all
    simpa using cost

theorem safe_end {k : Nat} (safe : M.Safe (k+1)) (kp : 0<k) (i : Nat) :
    (Q.on (Q.ends i) i).Safe k := by
  intro x y ne w hw
  cases w with
  | nil => exact kp
  | cons a tail =>
    obtain ⟨⟨xm,_,_⟩,⟨ym,_,_⟩⟩ := hw.2 a List.mem_cons_self
    have sub : Q.ends i⊆M.names := fun _ m=>Q.global_sub (Q.end_global i m)
    obtain ⟨p,wp,prior⟩ := Q.preceding hw (sub xm) (sub ym) (Q.mem_ends.mp xm).2.1 (Q.mem_ends.mp ym).2.1
    have all := join wp (Q.lift_word sub hw) (fun z m u h=>(List.mem_singleton.mp m) ▸ prior u h)
    have cost := safe x y ne _ all
    simpa using cost

theorem safe_mid {k : Nat} (safe : M.Safe (k+2)) (kp : 0<k) (i : Nat) :
    (Q.on (Q.mids i) i).Safe k := by
  intro x y ne w hw
  cases w with
  | nil => exact kp
  | cons a tail =>
    obtain ⟨⟨xm,_,_⟩,⟨ym,_,_⟩⟩ := hw.2 a List.mem_cons_self
    have sub : Q.mids i⊆M.names := fun _ m=>Q.global_sub (Q.mid_global i m)
    obtain ⟨p,wp,prior⟩ := Q.preceding hw (sub xm) (sub ym) (Q.mem_mids.mp xm).2.1 (Q.mem_mids.mp ym).2.1
    obtain ⟨q,wq,later⟩ := Q.following hw (sub xm) (sub ym) (Q.mem_mids.mp xm).2.2 (Q.mem_mids.mp ym).2.2
    have all := join wp (Q.lift_word sub hw) (fun z m u h=>(List.mem_singleton.mp m) ▸ prior u h)
    have cross : Before p q := by
      have a1 := prior a List.mem_cons_self
      have a2 := later a List.mem_cons_self
      exact lt_trans a1 (lt_of_le_of_lt (min_le_max) a2)
    have done := join all wq (by
      intro z m u hit;obtain rfl := List.mem_singleton.mp hit
      rcases List.mem_append.mp m with m|m
      · obtain rfl := List.mem_singleton.mp m;exact cross
      · exact later z m)
    have cost := safe x y ne _ done
    simp only [List.length_append,List.length_cons] at cost ⊢
    omega

end Grouping
end
end TraversalDS.Matrix
