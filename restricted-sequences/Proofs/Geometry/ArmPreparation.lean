import Geometry.ArmProgram
import Geometry.ArmEquivalence

/-! Independent linear preparation of an arbitrary tied array in the
one-arm model by ordinary near pushes and genuine thresholded FAR scans. -/
namespace DequeArmPrep
open DequeArm DequeEquiv
attribute [local instance] Classical.propDecidable

private structure FirstTop (n : Nat) (f : Word) (b : Nat) : Prop where
  inside : b<n
  upper : ∀i,i<n → f i≤f b
  first : ∀i,i<b → f i<f b

private theorem first_top (n : Nat) (f : Word) (pos : 0<n) : ∃b,FirstTop n f b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n=0
    · subst n
      exact ⟨0,by constructor <;> intros <;> simp_all⟩
    obtain ⟨b,inside,upper,first⟩ := ih (by omega)
    by_cases higher : f b < f n
    · refine ⟨n,?_,?_,?_⟩
      · omega
      · intro i lt
        by_cases last : i=n
        · simp [last]
        · have := upper i (by omega); omega
      · intro i lt; have := upper i lt; omega
    · refine ⟨b,?_,?_,?_⟩
      · omega
      · intro i lt
        by_cases last : i=n
        · subst i; omega
        · exact upper i (by omega)
      · exact first

private def Lead (f : Word) (b i : Nat) := i<b ∧ ∀j,j<b→f j≤f i

/-- In the reverse step, make the old global maxima strictly decrease from the
near end. The prefix maxima tie the first old global maximum and hence are
blocked by it when scanned from the far end. -/
private noncomputable def prior (n : Nat) (f : Word) (b : Nat) : Word := fun i=>
  if f i=f b then f b+1+(n-i:Nat)
  else if Lead f b i then f b+1+(n-b:Nat)
  else f i

private theorem prior_cap {n f b} (top : FirstTop n f b) (i : Nat) (ih : i<n) :
    prior n f b i < f b + (n:Nat) + 2 := by
  have := top.upper i ih
  have a := Nat.sub_le n i; have c := Nat.sub_le n b
  unfold prior; split <;> try split <;> omega
  omega

private theorem root_strict {n f} (top : FirstTop n f 0) (i : Nat) (pos : 0<i) (ih : i<n) :
    prior n f 0 i < prior n f 0 0 := by
  have hi := top.upper i ih
  have no : ¬Lead f 0 i := by simp [Lead]
  by_cases s : f i=f 0 <;> simp [prior,s,no] <;> omega

private theorem selected {n f b} (top : FirstTop n f b) (i : Nat) (ih : i<n) :
    FarSelected n (prior n f b) (f b) i ↔ f i=f b := by
  constructor
  · rintro ⟨record,cut⟩
    by_cases s : f i=f b
    · exact s
    by_cases lead : Lead f b i
    · have block := record b lead.1 top.inside
      simp [prior,s,lead] at block
    · have below := top.upper i ih
      simp [prior,s,lead] at cut
      omega
  · intro s
    have bi : b≤i := by
      apply Nat.le_of_not_gt
      intro ib
      have := top.first i ib
      omega
    refine ⟨?_,by simp [prior,s]; omega⟩
    intro j ij jn
    have no : ¬Lead f b j := fun lead=>by have := lead.1; omega
    have bound := top.upper j jn
    by_cases same : f j=f b <;> simp [prior,s,same,no] <;> omega

private def Weak (n : Nat) (f : Word) (i : Nat) := ∀y,i<y→y<n→f y≤f i
private noncomputable def weakIds (n : Nat) (f : Word) :=
  (List.range n).filter (fun i=>decide (Weak n f i))
private noncomputable def weakCount (n : Nat) (f : Word) := (weakIds n f).length
private theorem weak_cap (n : Nat) (f : Word) : weakCount n f≤n := by
  simpa [weakCount,weakIds] using (List.length_filter_le (fun i=>decide (Weak n f i)) (List.range n))

private theorem weak_preserved {n f b} (top : FirstTop n f b) {i : Nat} (ih : i<n) (old : Weak n f i) :
    Weak n (prior n f b) i := by
  by_cases same : f i=f b
  · exact fun y iy yn=>Int.le_of_lt (((selected top i ih).mpr same).1 y iy yn)
  · have bi : b<i := by
      rcases Nat.lt_trichotomy b i with lt | eq | gt
      · exact lt
      · exact False.elim (same (eq ▸ rfl))
      · have weak := old b gt top.inside; have bound := top.upper i ih; omega
    have ib : ¬Lead f b i := fun lead=>by have := lead.1; omega
    intro y iy yn
    have bound := old y iy yn
    have below := top.upper i ih
    have sy : f y≠f b := by omega
    have yb : ¬ Lead f b y := fun lead=>by have := lead.1; omega
    simpa [prior,same,ib,sy,yb] using bound

private theorem weak_mono {n f b} (top : FirstTop n f b) :
    weakCount n f≤weakCount n (prior n f b) := by
  have nd : (weakIds n f).Nodup := List.filter_sublist.nodup List.nodup_range
  apply nd.length_le_of_subset
  intro i hi
  simp only [weakIds,List.mem_filter,List.mem_range,decide_eq_true_eq] at hi ⊢
  exact ⟨hi.1,weak_preserved top hi.1 hi.2⟩

private theorem weak_increase {n f b} (top : FirstTop n f b) (nonfirst : 0<b) :
    weakCount n f + 1 ≤ weakCount n (prior n f b) := by
  obtain ⟨a,leftTop⟩ := first_top b f nonfirst
  have ab := leftTop.inside
  have an : a<n := Nat.lt_trans ab top.inside
  have yes : Lead f b a := ⟨ab,leftTop.upper⟩
  have notTop : f a≠f b := Int.ne_of_lt (top.first a ab)
  have oldMiss : ¬Weak n f a := fun h=>by have := h b ab top.inside; have := top.first a ab; omega
  have newHit : Weak n (prior n f b) a := by
    intro y ay yn
    have low := top.upper y yn
    by_cases sy : f y=f b
    · have byy : b≤y := by
        apply Nat.le_of_not_gt; intro h; have := top.first y h; omega
      simp [prior,sy,notTop,yes]; omega
    · by_cases ly : Lead f b y <;> simp [prior,sy,ly,notTop,yes] <;> omega
  have nd : (a::weakIds n f).Nodup := List.nodup_cons.mpr
    ⟨by simp [weakIds,oldMiss],List.filter_sublist.nodup List.nodup_range⟩
  apply nd.length_le_of_subset
  intro i hi
  rcases List.mem_cons.mp hi with eq | old
  · subst i; simp [weakIds,an,newHit]
  · simp only [weakIds,List.mem_filter,List.mem_range,decide_eq_true_eq] at old ⊢
    exact ⟨old.1,weak_preserved top old.1 old.2⟩

private theorem weak_tail (f : Word) (n : Nat) :
    weakCount (n+1) f ≤ 1 + weakCount n (fun i=>f (i+1)) := by
  have eq (i : Nat) : Weak (n+1) f (i+1) ↔ Weak n (fun j=>f (j+1)) i := by
    constructor
    · intro w y iy yn; exact w (y+1) (by omega) (by omega)
    · intro w y iy yn
      cases y with
      | zero => omega
      | succ y => exact w y (by omega) (by omega)
  unfold weakCount weakIds
  rw [List.range_succ_eq_map]
  by_cases head : Weak (n+1) f 0 <;> simp [head,List.filter_map,Function.comp_def,eq,Nat.add_comm]

/-- Maxima of an interval containing a known level witness are exactly the
positions attaining that level. -/
private theorem at_level {f : Word} {l h x q : Nat} {high : Int}
    (qt : l≤q ∧ q≤h ∧ f q=high) (upper : ∀i,l≤i→i≤h→f i≤high) :
    Maximizes f l h x ↔ l≤x ∧ x≤h ∧ f x=high := by
  constructor
  · rintro ⟨lo,hi,m⟩
    have low := m q qt.1 qt.2.1
    have top := upper x lo hi; have := qt.2.2
    exact ⟨lo,hi,by omega⟩
  · rintro ⟨lo,hi,eq⟩
    exact ⟨lo,hi,fun y a b=>eq ▸ upper y a b⟩

private theorem congr_interval {f g : Word} {l h x : Nat}
    (agree : ∀i,l≤i→i≤h→f i=g i) : Maximizes f l h x ↔ Maximizes g l h x := by
  constructor <;> rintro ⟨lo,hi,best⟩ <;> refine ⟨lo,hi,?_⟩ <;> intro y a b
  · rw [←agree y a b,←agree x lo hi]; exact best y a b
  · rw [agree y a b,agree x lo hi]; exact best y a b

/-- One FAR returns the split profile to every prescribed tied interval
maximum, including intervals lying wholly before the first global maximum. -/
private theorem restore {n f b} (top : FirstTop n f b) :
    let g := prior n f b
    let hi := f b + (n:Nat) + 2
    Equivalent n f (stamp g (FarSelected n g (f b)) hi) := by
  let g := prior n f b
  let hi := f b + (n:Nat) + 2
  let out := stamp g (FarSelected n g (f b)) hi
  change Equivalent n f out
  have root (i : Nat) (hn : i<n) (yes : f i=f b) : out i=hi := by
    have picked := (selected top i hn).mpr yes
    simp [out,stamp,g,picked]
  have bg (i : Nat) (hn : i<n) (no : f i≠f b) : out i=g i := by
    have missed := fun hit=>(no ((selected top i hn).mp hit))
    exact ite_eq_right missed
  have outCap (i : Nat) (hn : i<n) : out i≤hi := by
    by_cases si : f i=f b
    · exact Int.le_of_eq (root i hn si)
    · rw [bg i hn si]; exact Int.le_of_lt (prior_cap top i hn)
  intro l h x hn
  by_cases global : ∃q,l≤q ∧ q≤h ∧ f q=f b
  · obtain ⟨q,lq,qh,qual⟩ := global
    rw [at_level ⟨lq,qh,qual⟩ (fun i _ ih=>top.upper i (by omega)),
        at_level ⟨lq,qh,root q (by omega) qual⟩ (fun i _ ih=>outCap i (by omega))]
    constructor
    · rintro ⟨lo,xh,on⟩; exact ⟨lo,xh,root x (by omega) on⟩
    · rintro ⟨lo,xh,on⟩
      refine ⟨lo,xh,?_⟩
      by_cases s : f x=f b
      · exact s
      · have old := bg x (by omega) s
        have low := prior_cap top x (by omega)
        change out x=f b+(n:Nat)+2 at on; change out x=prior n f b x at old
        omega
  · have none (i : Nat) (lo : l≤i) (ih : i≤h) : f i≠f b :=
        fun eq => global ⟨i,lo,ih,eq⟩
    by_cases has : ∃q,l≤q ∧ q≤h ∧ Lead f b q
    · obtain ⟨q,lq,qh,qb,qmax⟩ := has
      have hb : h<b := by
        apply Nat.lt_of_not_ge
        intro le
        exact global ⟨b,by omega,le,rfl⟩
      let a : Int := f b+1+(n-b:Nat)
      have outCase (i : Nat) (li : l≤i) (ih : i≤h) :
          out i = if f i=f q then a else f i := by
        rw [bg i (by omega) (none i li ih)]
        have full (lead : Lead f b i) : f i=f q := by
          have := lead.2 q qb; have := qmax i (by omega); omega
        by_cases eq : f i=f q
        · have head : Lead f b i := ⟨by omega,fun j jb=>eq ▸ qmax j jb⟩
          simp only [g,prior,ite_eq_right (none i li ih),ite_eq_left head,ite_eq_left eq,a]
        · have miss : ¬Lead f b i := fun h=>eq (full h)
          simp [g,prior,none i li ih,eq,miss]
      have qt : out q=a := by simp [outCase q lq qh]
      have small (i : Nat) (li : l≤i) (ih : i≤h) : f i<a := by
        have := top.upper i (by omega); dsimp [a]; omega
      have up (i : Nat) (li : l≤i) (ih : i≤h) : out i ≤ a := by
        rw [outCase i li ih]; split <;> have := small i li ih <;> omega
      rw [at_level ⟨lq,qh,rfl⟩ (fun i _ ih=>qmax i (by omega)),
          at_level ⟨lq,qh,qt⟩ up]
      constructor
      · rintro ⟨lo,xh,eq⟩; exact ⟨lo,xh,by simp [outCase x lo xh,eq]⟩
      · rintro ⟨lo,xh,val⟩; refine ⟨lo,xh,?_⟩
        by_cases eq : f x=f q
        · exact eq
        · have old := outCase x lo xh; simp [eq] at old
          have := small x lo xh; omega
    · apply congr_interval
      intro i li ih
      have missing : ¬Lead f b i := fun h=>has ⟨i,li,ih,h⟩
      rw [bg i (by omega) (none i li ih)]
      simp [g,prior,none i li ih,missing]

end DequeArmPrep

namespace DequeArmPrep
open DequeArm DequeEquiv
attribute [local instance] Classical.propDecidable

/-- All commands in the preparation are either a physical new minimum or an
externally supplied, honest reverse scan without any deletion. -/
def PrepOp : Command → Prop
  | .push | .far _ => True
  | .near | .idle => False

private def material (n : Nat) (f : Word) := (List.range n).map f

private theorem material_len (n : Nat) (f : Word) : (material n f).length=n := by simp [material]

private theorem material_at (n : Nat) (f : Word) (i : Nat) (hn : i<n) :
    atHeight (material n f) i=f i := by
  simp [atHeight,material,hn]

private theorem material_shift (n : Nat) (f : Word) :
    Equivalent (n+1) f (atHeight (f 0 :: material n (fun i=>f (i+1)))) := by
  apply equal_equiv; intro i ih
  cases i with
  | zero => simp
  | succ i =>
    have := material_at n (fun j=>f (j+1)) i (by omega)
    simpa only [height_cons] using this.symm

private structure Made (n : Nat) (f : Word) (w : List Command) : Prop where
  permitted : ∀c∈w, PrepOp c
  size : (wordRun 0 [] w).length=n
  equivalent : Equivalent n f (atHeight (wordRun 0 [] w))
  fresh : Fresh (w.length:Int) (wordRun 0 [] w)

private theorem after_far {n f b} (top : FirstTop n f b) {w : List Command}
    (m : Made n (prior n f b) w) :
    ∃cut, Made n f (w++[.far cut]) := by
  let xs := wordRun 0 [] w
  let g := prior n f b
  let mtime := (w.length:Int)
  have old : Equivalent n g (atHeight xs) := m.equivalent
  have size : xs.length=n := m.size
  obtain ⟨cut,masks⟩ := matched_far_cut old (f b)
  let scan := scanFar mtime cut xs
  have run : wordRun 0 [] (w++[.far cut])=scan := by simp [wordRun_append,wordRun,Command.step,scan,scanFar,xs,mtime]
  have scanSize : scan.length=n := by simp [scan,size]
  have scanAt (i : Nat) (inside : i<n) :
      atHeight scan i = stamp (atHeight xs) (FarSelected n (atHeight xs) cut) mtime i := by
    have actual := scanFar_at mtime cut xs i (by omega)
    simpa [stamp,size,scan] using actual
  have eqAfter := stamp_equiv old masks (fun i ih=>prior_cap top i ih)
    (fun i ih=>(m.fresh i (by change i<xs.length; omega)))
  have all := (restore top).trans (eqAfter.trans (equal_equiv (fun i h=>(scanAt i h).symm)))
  refine ⟨cut,⟨?_,?_,?_,?_⟩⟩
  · intro c hc
    rcases List.mem_append.mp hc with cw | last
    · exact m.permitted c cw
    · obtain rfl := List.mem_singleton.mp last; trivial
  · rw [run]; exact scanSize
  · rw [run]; exact all
  · rw [run]
    intro i ih
    have inN : i<n := by omega
    have atI := scanAt i inN
    have older := m.fresh i (by change i<xs.length; omega)
    dsimp only [stamp] at atI
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    change atHeight scan i < mtime+1
    change atHeight xs i<mtime at older
    split at atI <;> omega

private theorem after_push {n f} (top : FirstTop (n+1) f 0) {w : List Command}
    (m : Made n (fun i=>prior (n+1) f 0 (i+1)) w) :
    Made (n+1) (prior (n+1) f 0) (w++[.push]) := by
  let g := prior (n+1) f 0
  let xs := wordRun 0 [] w
  let ys := material n (fun i=>g (i+1))
  let mtime := (w.length:Int)
  have sizeX : xs.length=n := m.size
  have sizeY : ys.length=n := material_len _ _
  have fy : Fresh (g 0) ys := by
    intro i ih
    have bound : i<n := by omega
    rw [show atHeight ys i=g (i+1) from material_at _ _ _ bound]
    exact root_strict top _ (by omega) (by omega)
  have xy : Profiles ys xs := by
    refine ⟨by omega,?_⟩
    rw [sizeY]
    exact (equal_equiv (fun i hi=>material_at _ _ i hi)).trans m.equivalent
  have e := profiles_push xy fy m.fresh
  have run : wordRun 0 [] (w++[.push])=mtime::xs := by simp [wordRun_append,wordRun,Command.step,mtime,xs]
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with cw | last
    · exact m.permitted c cw
    · obtain rfl := List.mem_singleton.mp last; trivial
  · rw [run]; simp [sizeX]
  · rw [run]
    apply (material_shift n g).trans
    have he := e.2
    change Equivalent (ys.length+1) _ _ at he
    rw [sizeY] at he; exact he
  · rw [run]
    intro i ih
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    change atHeight (mtime::xs) i<mtime+1
    cases i with
    | zero => simp; omega
    | succ i =>
      have old := m.fresh i (by change i<xs.length; simpa using ih)
      simpa only [height_cons] using (show atHeight xs i<mtime+1 from by change atHeight xs i<mtime at old; omega)

/-- The potential is three times the current length minus the number of weak
suffix records. Every one of the forward commands has a unit reverse payment. -/
private theorem construct (n : Nat) (f : Word) :
    ∃ w : List Command, Made n f w ∧ w.length+weakCount n f≤3*n := by
  cases n with
  | zero =>
    exact ⟨[],⟨by simp,rfl,fun _ _ _ hn=>False.elim (Nat.not_lt_zero _ hn),
      fun _ hn=>False.elim (Nat.not_lt_zero _ hn)⟩,by simp [weakCount,weakIds]⟩
  | succ n =>
    obtain ⟨b,top⟩ := first_top (n+1) f (by omega)
    by_cases atHead : b=0
    · subst b
      let g := prior (n+1) f 0
      have keep := weak_mono top
      have tails := weak_tail g n
      have sub := weak_cap n (fun i=>g (i+1))
      have orig := weak_cap (n+1) f
      have progress : 3*n-weakCount n (fun i=>g (i+1)) < 3*(n+1)-weakCount (n+1) f := by
        change weakCount (n+1) f≤weakCount (n+1) g at keep
        omega
      obtain ⟨w,done,budget⟩ := construct n (fun i=>g (i+1))
      have head := after_push top done
      obtain ⟨cut,whole⟩ := after_far top head
      refine ⟨(w++[.push])++[.far cut],whole,?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil]
      change weakCount (n+1) f≤weakCount (n+1) g at keep
      omega
    · let g := prior (n+1) f b
      have more := weak_increase top (by omega)
      have sub := weak_cap (n+1) g
      have orig := weak_cap (n+1) f
      change weakCount (n+1) f+1≤weakCount (n+1) g at more
      have progress : 3*(n+1)-weakCount (n+1) g < 3*(n+1)-weakCount (n+1) f := by omega
      obtain ⟨w,done,budget⟩ := construct (n+1) g
      obtain ⟨cut,whole⟩ := after_far top done
      refine ⟨w++[.far cut],whole,?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil]; omega
termination_by 3*n-weakCount n f

/-- Starting from empty, at most 3n ordinary near pushes and threshold FARs
prepare the complete interval-maximizer profile of any given tied height list.
The constructed physical timestamps are the consecutive natural dates 0,... . -/
theorem preparation (xs : List Int) :
    ∃ w : List Command, (∀c∈w, PrepOp c) ∧ w.length≤3*xs.length ∧
      Profiles xs (wordRun 0 [] w) ∧ Fresh (w.length:Int) (wordRun 0 [] w) := by
  obtain ⟨w,m,cap⟩ := construct xs.length (atHeight xs)
  exact ⟨w,m.permitted,by omega,⟨m.size.symm,m.equivalent⟩,m.fresh⟩

end DequeArmPrep
