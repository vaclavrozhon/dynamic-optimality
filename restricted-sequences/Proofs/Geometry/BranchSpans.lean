import Geometry.GroupIncidence

/-! A binary rank is a singleton. Each interval between such ranks is a single
part. Restricting the construction to a subinterval only clips the outside
parts and preserves every interior boundary. -/
namespace DequeSplit.BranchSpans

private def Cut (flags : List Nat) (j : Nat) : Prop := j ∈ flags ∨ j+1 ∈ flags
private instance (fs : List Nat) (j : Nat) : Decidable (Cut fs j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Number of additional keys before the first internal cut, capped at fuel. -/
private def extra (fs : List Nat) (b n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n+1 => if Cut fs b then 0 else extra fs (b+1) n + 1

private theorem extra_le (fs : List Nat) (b n : Nat) : extra fs b n ≤ n := by
  induction n generalizing b with
  | zero => simp [extra]
  | succ n ih => unfold extra; split <;> have := ih (b+1) <;> omega

private theorem extra_open (fs : List Nat) (b n : Nat) :
    ∀ j, b ≤ j → j < b + extra fs b n → ¬ Cut fs j := by
  induction n generalizing b with
  | zero => intro j l h; simp [extra] at h; omega
  | succ n ih =>
    intro j lo hi
    simp only [extra] at hi
    split at hi
    · omega
    next nc =>
      by_cases eq : j=b
      · simpa [eq] using nc
      · exact ih (b+1) j (by omega) (by omega)

private theorem extra_stop (fs : List Nat) (b n : Nat) :
    extra fs b n < n → Cut fs (b + extra fs b n) := by
  induction n generalizing b with
  | zero => simp [extra]
  | succ n ih =>
    rw [extra]; split
    next c => simpa using fun (_ : 0 < n+1) => c
    next =>
      intro h
      have c := ih (b+1) (by omega)
      rw [show b + (extra fs (b+1) n + 1) = b+1+extra fs (b+1) n by omega]; exact c

def spans (flags : List Nat) (base len : Nat) : List Span :=
  match len with
  | 0 => []
  | n+1 =>
    let d := extra flags base n
    ⟨base,base+d+1⟩ :: spans flags (base+d+1) (n-d)
termination_by len
decreasing_by omega

def widths (fs : List Nat) (b n : Nat) : List Nat :=
  (spans fs b n).map (fun g => g.hi-g.lo)

private inductive Tiling (fs : List Nat) (e : Nat) : Nat → List Span → Prop
  | nil : Tiling fs e e []
  | cons {b h : Nat} {gs : List Span} (pos : b<h) (fit : h≤e)
      (nocut : ∀j, b≤j → j+1<h → ¬Cut fs j)
      (stop : h<e → Cut fs (h-1)) (tail : Tiling fs e h gs) :
      Tiling fs e b (⟨b,h⟩::gs)

private theorem tiles (fs : List Nat) (b n : Nat) : Tiling fs (b+n) b (spans fs b n) := by
  induction n using Nat.strongRecOn generalizing b with
  | ind n ih =>
    cases n with
    | zero => simpa [spans] using (Tiling.nil : Tiling fs b b [])
    | succ n =>
      rw [spans]
      let d := extra fs b n
      have dle : d≤n := extra_le fs b n
      change Tiling fs (b+(n+1)) b (⟨b,b+d+1⟩ :: spans fs (b+d+1) (n-d))
      apply Tiling.cons (by omega) (by omega)
      · intro j l h; exact extra_open fs b n j l (by change j < b+d; omega)
      · intro h
        have c := extra_stop fs b n (by change d<n; omega)
        simpa [d] using c
      · have t := ih (n-d) (by omega) (b+d+1)
        have eq : b+d+1+(n-d) = b+(n+1) := by omega
        simpa only [eq] using t

private theorem Tiling.bounds {fs e b gs} (t : Tiling fs e b gs) :
    ∀ g ∈ gs, b ≤ g.lo ∧ g.lo < g.hi ∧ g.hi ≤ e := by
  induction t with
  | nil => simp
  | @cons b h gs pos fit nc stop tail ih =>
    intro g m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨Nat.le_refl _,pos,fit⟩
    · have ⟨l,p,r⟩ := ih g m; exact ⟨by omega,p,r⟩

theorem span_bounds {fs b n g} (m : g ∈ spans fs b n) :
    b ≤ g.lo ∧ g.lo < g.hi ∧ g.hi ≤ b+n := (tiles fs b n).bounds g m

private theorem Tiling.internal {fs e b gs} (t : Tiling fs e b gs) :
    ∀g∈gs, ∀ j, g.lo ≤ j → j+1 < g.hi → ¬ Cut fs j := by
  induction t with
  | nil => simp
  | cons pos fit nc stop tail ih =>
    intro g m; rcases List.mem_cons.mp m with rfl|m
    · exact nc
    · exact ih _ m

private theorem Tiling.cover {fs e b gs} (t : Tiling fs e b gs) :
    ∀ k, b ≤ k → k < e → ∃ g∈gs, g.holds k := by
  induction t with
  | nil => intro k lo hi; omega
  | @cons b h gs pos fit nc stop tail ih =>
    intro k lo hi
    by_cases s : k<h
    · exact ⟨_,List.mem_cons_self,lo,s⟩
    · obtain ⟨g,m,hg⟩ := ih k (by omega) hi
      exact ⟨g,List.mem_cons_of_mem _ m,hg⟩

theorem covers (fs : List Nat) (b n k : Nat) (lo : b≤k) (hi : k<b+n) :
    ∃ g∈spans fs b n, g.holds k := (tiles fs b n).cover k lo hi

private theorem Tiling.separated {fs e b gs} (t : Tiling fs e b gs) :
    gs.Pairwise (fun g h=>g.hi≤h.lo) := by
  induction t with
  | nil => exact .nil
  | cons _ _ _ _ tail ih => exact .cons (fun g m => (tail.bounds g m).1) ih

theorem spans_disjoint (fs : List Nat) (b n : Nat) :
    (spans fs b n).Pairwise (fun g h=>g.hi≤h.lo) := (tiles fs b n).separated

private theorem Tiling.endCut {fs e b gs} (t : Tiling fs e b gs) :
    ∀g∈gs, g.hi<e → Cut fs (g.hi-1) := by
  induction t with
  | nil => simp
  | cons pos fit nc stop tail ih =>
    intro g m; rcases List.mem_cons.mp m with rfl|m
    · exact stop
    · exact ih _ m

theorem refines {fs b n N g} (fit : b+n≤N) (mem : g∈spans fs b n) :
    ∃ G∈spans fs 0 N, G.lo ≤ g.lo ∧ g.hi ≤ G.hi := by
  obtain ⟨_,gp,gh⟩ := span_bounds mem
  obtain ⟨G,M,l,h⟩ := covers fs 0 N g.lo (by omega) (by omega)
  refine ⟨G,M,l,?_⟩
  apply Classical.byContradiction; intro below
  have E := (tiles fs 0 N).endCut G M (by omega)
  exact ((tiles fs b n).internal g mem (G.hi-1) (by omega) (by omega)) E

private theorem Tiling.sum {fs e b gs} (t : Tiling fs e b gs) :
    (gs.map (fun g=>g.hi-g.lo)).sum + b=e := by
  induction t with
  | nil => simp
  | cons pos fit nc stop tail ih => simp only [List.map_cons,List.sum_cons]; omega

theorem widths_sum (fs : List Nat) (b n : Nat) : (widths fs b n).sum=n := by
  have s := (tiles fs b n).sum; unfold widths; omega

theorem widths_positive {fs b n w} (mw : w∈widths fs b n) : 0<w := by
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp mw
  have h := (span_bounds m).2.1; omega

theorem span_homogeneous {fs b n g} (m : g∈spans fs b n) :
    (g.hi=g.lo+1 ∧ g.lo∈fs) ∨ (∀k, g.holds k → k∉fs) := by
  by_cases has : ∃k, g.holds k ∧ k∈fs
  · obtain ⟨k,⟨l,h⟩,fk⟩ := has
    have nc := (tiles fs b n).internal g m
    have atLeft : k=g.lo := by
      apply Classical.byContradiction; intro ne
      have notcut := nc (k-1) (by omega) (by omega)
      apply notcut; right; simpa [Nat.sub_add_cancel (show 1≤k by omega)] using fk
    subst k
    have exactWidth : g.hi=g.lo+1 := by
      apply Classical.byContradiction; intro ne
      exact (nc g.lo (by omega) (by omega)) (Or.inl fk)
    exact .inl ⟨exactWidth,fk⟩
  · exact .inr (fun k hk fk=>has ⟨k,hk,fk⟩)

private theorem Tiling.single {fs e b gs} (t : Tiling fs e b gs) :
    ∀ G∈gs, ∀ l r, G.lo≤l → r≤G.hi → l<r →
      (gs.filter (fun g=>decide (g.lo<r ∧ l<g.hi))).length≤1 := by
  induction t with
  | nil => simp
  | @cons b h gs pos fit nc stop tail ih =>
    intro G m l r ll rr pp
    rcases List.mem_cons.mp m with rfl|m
    · change b≤l at ll
      change r≤h at rr
      have zero : gs.filter (fun g=>decide (g.lo<r ∧ l<g.hi))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro g m; have h := (tail.bounds g m).1
        simp; omega
      have hit : b<r ∧ l<h := by omega
      rw [List.filter_cons_of_pos (by simpa using hit),zero]; exact Nat.le_refl 1
    · have sep := (tail.bounds G m).1
      have miss : ¬(b<r ∧ l<h) := by omega
      simpa [List.filter_cons,miss] using ih G m l r ll rr pp

private theorem Tiling.admissible {fs e b gs} (t : Tiling fs e b gs) (N : Nat)
    (ref : ∀ g∈gs, ∃ G∈spans fs 0 N, G.lo ≤ g.lo ∧ g.hi ≤ G.hi) :
    Admissible (spans fs 0 N) b (gs.map (fun g=>g.hi-g.lo)) := by
  induction t with
  | nil => trivial
  | @cons b h gs pos fit nc stop tail ih =>
    obtain ⟨G,M,ll,hh⟩ := ref ⟨b,h⟩ List.mem_cons_self
    change Admissible _ b ((h-b)::gs.map _)
    have eq : b+(h-b)=h := by omega
    refine ⟨by omega,?_,?_⟩
    · unfold Uniform; rw [eq]
      exact (tiles fs 0 N).single G M b h ll hh pos
    · rw [eq]
      exact ih (fun g m=>ref g (List.mem_cons_of_mem _ m))

theorem admissible_widths (fs : List Nat) (b n N : Nat) (fit : b+n≤N) :
    Admissible (spans fs 0 N) b (widths fs b n) :=
  (tiles fs b n).admissible N (fun _ m =>refines fit m)

private def charge (fs : List Nat) (b e : Nat) : Nat :=
  (fs.filter (fun k=>decide (b≤k ∧ k<e))).length

def count (fs : List Nat) (b n : Nat) : Nat := charge fs b (b+n)

private theorem charge_split (fs : List Nat) {b h e : Nat} (lo : b≤h) (hi : h≤e) :
    charge fs b e=charge fs b h+charge fs h e := by
  induction fs with
  | nil => simp [charge]
  | cons k fs ih =>
    by_cases a : b≤k ∧ k<h
    · have c : b≤k ∧ k<e := by omega
      have d : ¬(h≤k ∧ k<e) := by omega
      simp [charge,a,c] at ih ⊢ <;> omega
    · by_cases d : h≤k ∧ k<e
      · have c : b≤k ∧ k<e := by omega
        simp [charge,c,d] at ih ⊢ <;> omega
      · have c : ¬(b≤k ∧ k<e) := by omega
        simp [charge,a,c,d] at ih ⊢ <;> omega

private theorem charge_first {fs : List Nat} {b h : Nat} (m : b∈fs) (p : b<h) :
    0<charge fs b h := by
  have mb : b∈fs.filter (fun k=>decide (b≤k ∧ k<h)) := List.mem_filter.mpr ⟨m,by simp [p]⟩
  exact List.length_pos_iff.mpr (fun eq=> by rw [eq] at mb; exact List.not_mem_nil mb)

private theorem Tiling.size {fs e b gs} (t : Tiling fs e b gs) :
    gs.length ≤ 2*charge fs b e + (if b∈fs then 0 else 1) := by
  induction t with
  | nil => simp
  | @cons b h gs pos fit nc stop tail ih =>
    have add := charge_split fs (Nat.le_of_lt pos) fit
    by_cases fb : b∈fs
    · have p := charge_first fb pos
      simp [fb] at ⊢; split at ih <;> omega
    · by_cases last : h=e
      · have empty : gs=[] := by
          cases gs with
          | nil => rfl
          | cons g rest => have := tail.bounds g List.mem_cons_self; omega
        simp [fb,empty]
      · have c := stop (by omega)
        have fh : h∈fs := by
          rcases c with fm|fh
          · by_cases one : b+1=h
            · have := Nat.sub_add_cancel (show 1≤h by omega)
              have eq : h-1=b := by omega
              exact (fb (eq ▸ fm)).elim
            · have jj : b≤h-2 := by omega
              have q := nc (h-2) jj (by omega)
              apply False.elim; apply q; right
              rwa [show h-2+1=h-1 by omega]
          · simpa [Nat.sub_add_cancel (show 1≤h by omega)] using fh
        simp [fb,fh] at ih ⊢; omega

theorem spans_length (fs : List Nat) (b n : Nat) :
    (spans fs b n).length ≤ 2*count fs b n+1 := by
  have h := (tiles fs b n).size
  unfold count; split at h <;> omega

@[simp] theorem widths_one (fs : List Nat) (b : Nat) : widths fs b 1=[1] := by
  simp [widths,spans,extra]

end DequeSplit.BranchSpans
