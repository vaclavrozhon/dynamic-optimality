import Audits.HorizontalPattern

/-! Direct construction of the five-row chunks used for a horizontal double
in the fourth row group. The endpoint of each chunk is an actual occupied
tile. Two endpoints have a same-row pair in their intervening closed span. -/
namespace DequeHorizontal
open DequeMatrix DequeOscMatrix

abbrev Pixel := Fin 5 × Nat
def Thin (xs : List Pixel) := (xs.map Prod.fst).Nodup

theorem row_clash {xs : List Pixel} (distinct : xs.Nodup) (bad : ¬ Thin xs) :
    ∃a∈xs, ∃b∈xs,a.1=b.1 ∧ a.2<b.2 := by
  induction xs with
  | nil => simp [Thin] at bad
  | cons x xs ih =>
    obtain ⟨xn,nd⟩ := List.nodup_cons.mp distinct
    by_cases e : Thin xs
    · have seen : x.1∈xs.map Prod.fst := by
        apply Classical.byContradiction
        intro h
        exact bad (List.nodup_cons.mpr ⟨h,e⟩)
      obtain ⟨y,ym,eq⟩ := List.mem_map.mp seen
      have neq : y.2≠x.2 := by
        intro h
        have : y=x := Prod.ext eq h
        exact xn (this ▸ ym)
      by_cases lt : y.2<x.2
      · exact ⟨y,List.mem_cons_of_mem _ ym,x,List.mem_cons_self,eq,lt⟩
      · exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ ym,eq.symm,by omega⟩
    · obtain ⟨a,ha,b,hb,eq,lt⟩ := ih nd e
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,eq,lt⟩

structure Piece (m : Matrix) (i n : Nat) where
  lo : Nat
  hi : Nat
  ordered : lo≤hi
  bound : hi<n
  cells : List Pixel
  inside : ∀a∈cells,5*lo≤a.2 ∧ a.2<5*hi+5
  actual : ∀a∈cells,m (5*i+a.1.val) a.2=true
  distinct : cells.Nodup
  endpoint : ∃a∈cells,5*hi≤a.2
  shape : Thin cells ∨ (lo=hi ∧ cells.length≤25)

def Before {m : Matrix} {i n} (a b : Piece m i n) := a.hi < b.lo
def MiddlePair (m : Matrix) (i l h : Nat) :=
  ∃r : Fin 5,∃x y,5*l≤x ∧ x<y ∧ y<5*h+5 ∧ m (5*i+r.val) x=true ∧ m (5*i+r.val) y=true

theorem MiddlePair.mono {m : Matrix} {i l h l' h' : Nat}
    (e : MiddlePair m i l h) (le : l'≤l) (ge : h≤h') : MiddlePair m i l' h' := by
  obtain ⟨r,x,y,lb,lt,hb,a,b⟩ := e
  exact ⟨r,x,y,by omega,lt,by omega,a,b⟩

namespace Piece

variable {m : Matrix} {i n : Nat}

theorem disjoint (a b : Piece m i n) (h : Before a b) :
    (a.cells++b.cells).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨a.distinct,b.distinct,?_⟩
  intro x xm y ym eq
  subst y
  have p := (a.inside x xm).2
  have q := (b.inside x ym).1
  change a.hi<b.lo at h
  omega

def merge (a b : Piece m i n) (h : Before a b) (thin : Thin (a.cells++b.cells)) : Piece m i n where
  lo := a.lo
  hi := b.hi
  ordered := Nat.le_trans a.ordered (Nat.le_trans (Nat.le_of_lt h) b.ordered)
  bound := b.bound
  cells := a.cells++b.cells
  inside := by
    intro x xm
    have h₁:=a.ordered;have h₂:=b.ordered;change a.hi<b.lo at h
    rcases List.mem_append.mp xm with l|r
    · have := a.inside x l;omega
    · have := b.inside x r;omega
  actual := by
    intro x xm;rcases List.mem_append.mp xm with l|r
    · exact a.actual x l
    · exact b.actual x r
  distinct := a.disjoint b h
  endpoint := by
    obtain ⟨x,mem,lo⟩:=b.endpoint
    exact ⟨x,List.mem_append_right _ mem,lo⟩
  shape := Or.inl thin

theorem clash (a b : Piece m i n) (h : Before a b) (tile : a.lo=a.hi)
    (bad : ¬Thin (a.cells++b.cells)) : MiddlePair m i a.hi b.hi := by
  obtain ⟨x,hx,y,hy,eq,ord⟩ := row_clash (a.disjoint b h) bad
  have real (z : Pixel) (hz : z∈a.cells++b.cells) :
      5*a.hi≤z.2 ∧ z.2<5*b.hi+5 ∧ m (5*i+z.1.val) z.2=true := by
    have bnd:=b.ordered;change a.hi<b.lo at h
    rcases List.mem_append.mp hz with l|r
    · have := a.inside z l;exact ⟨by omega,by omega,a.actual z l⟩
    · have := b.inside z r;exact ⟨by omega,by omega,b.actual z r⟩
  have px:=real x hx;have py:=real y hy
  exact ⟨x.1,x.2,y.2,px.1,ord,py.2.1,px.2.2,eq ▸ py.2.2⟩

end Piece

/-- A partition of an input band, certified on the actual end tiles. -/
structure Packed (m : Matrix) (i n : Nat) where
  parts : List (Piece m i n)
  ordered : parts.Pairwise Before
  pairs : parts.Pairwise (fun a b=>MiddlePair m i a.hi b.hi)

namespace Packed
variable {m : Matrix} {i n : Nat}

def empty (m : Matrix) (i n : Nat) : Packed m i n := ⟨[],.nil,.nil⟩

noncomputable def rawAdd (t : Piece m i n) (ps : List (Piece m i n)) : List (Piece m i n) := by
  classical
  exact match ps with
  | [] => [t]
  | a::rest => if h : Before t a ∧ Thin (t.cells++a.cells) then t.merge a h.1 h.2::rest else t::a::rest

noncomputable def add (t : Piece m i n) (tile : t.lo=t.hi) (G : Packed m i n)
    (earlier : ∀b∈G.parts,Before t b) : Packed m i n := by
  classical
  refine ⟨rawAdd t G.parts,?_,?_⟩
  · obtain ⟨ps,ord,pairs⟩ := G
    cases ps with
    | nil => simp [rawAdd]
    | cons a ps =>
      have ta := earlier a List.mem_cons_self
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
      by_cases thin : Thin (t.cells++a.cells)
      · simp only [rawAdd,dif_pos (And.intro ta thin)]
        exact List.pairwise_cons.mpr ⟨head,tail⟩
      · simp only [rawAdd,dif_neg (show ¬(Before t a ∧ Thin (t.cells++a.cells)) from fun h=>thin h.2)]
        exact List.pairwise_cons.mpr ⟨earlier,ord⟩
  · obtain ⟨ps,ord,pairs⟩ := G
    cases ps with
    | nil => simp [rawAdd]
    | cons a ps =>
      have ta := earlier a List.mem_cons_self
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
      obtain ⟨witnesses,more⟩ := List.pairwise_cons.mp pairs
      by_cases thin : Thin (t.cells++a.cells)
      · simp only [rawAdd,dif_pos (And.intro ta thin)]
        exact List.pairwise_cons.mpr ⟨witnesses,more⟩
      · have corridor:=t.clash a ta tile thin
        simp only [rawAdd,ta,thin,and_false,dif_neg,not_false_eq_true]
        refine List.pairwise_cons.mpr ⟨?_,pairs⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|mem
        · exact corridor
        · exact corridor.mono (Nat.le_refl _) (Nat.le_trans (Nat.le_of_lt (head b mem)) b.ordered)

theorem add_mass (t : Piece m i n) (tile : t.lo=t.hi) (G : Packed m i n)
    (earlier : ∀b∈G.parts,Before t b) :
    (((G.add t tile earlier).parts).map (fun a=>a.cells.length)).sum =
      t.cells.length+(G.parts.map (fun a=>a.cells.length)).sum := by
  classical
  obtain ⟨ps,ord,psh⟩:=G
  cases ps with
  | nil => simp [add,rawAdd]
  | cons a ps =>
    have ta := earlier a List.mem_cons_self
    by_cases e : Thin (t.cells++a.cells) <;> simp [add,rawAdd,ta,e,Piece.merge,Nat.add_assoc]

theorem add_from (t : Piece m i n) (tile : t.lo=t.hi) (G : Packed m i n)
    (earlier : ∀b∈G.parts,Before t b) : ∀b∈(G.add t tile earlier).parts,t.lo≤b.lo := by
  classical
  obtain ⟨ps,ord,psh⟩:=G
  cases ps with
  | nil => simp [add,rawAdd]
  | cons a ps =>
    intro b hb
    have all (u : Piece m i n) (mem : u∈a::ps) : t.lo≤u.lo := Nat.le_trans t.ordered (Nat.le_of_lt (earlier _ mem))
    by_cases e : Thin (t.cells++a.cells)
    · have ta := earlier a List.mem_cons_self
      simp only [add,rawAdd,dif_pos (And.intro ta e),List.mem_cons] at hb
      rcases hb with rfl|mem
      · exact Nat.le_refl _
      · exact all _ (List.mem_cons_of_mem _ mem)
    · simp only [add,rawAdd,dif_neg (show ¬(Before t a ∧ Thin (t.cells++a.cells)) from fun h=>e h.2),List.mem_cons] at hb
      rcases hb with rfl|rfl|mem
      · exact Nat.le_refl _
      · exact all _ List.mem_cons_self
      · exact all _ (List.mem_cons_of_mem _ mem)

end Packed
end DequeHorizontal
