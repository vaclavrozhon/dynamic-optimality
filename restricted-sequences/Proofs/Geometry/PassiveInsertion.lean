import Geometry.PassiveFrontier

namespace DequeSplit.PassiveFrontier
open DequeHeights DequePathSearch

theorem frontier_witness (xs : List Int) (v : Int) :
    v∈frontier xs ↔ ∃L R : List Int,xs=L++v::R ∧ ∀x∈L,x<v := by
  induction xs with
  | nil => simp [frontier]
  | cons x xs ih =>
    constructor
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact ⟨[],xs,rfl,by simp⟩
      · obtain ⟨mem,above⟩:=Finset.mem_filter.mp hv
        obtain ⟨L,R,eq,guard⟩:=ih.mp mem
        exact ⟨x::L,R,by simp [eq],by simpa using And.intro above guard⟩
    · rintro ⟨L,R,eq,guard⟩
      cases L with
      | nil => simp at eq; simp [frontier,eq.1]
      | cons a L =>
        obtain ⟨rfl,tail⟩:=List.cons.inj eq
        apply Finset.mem_insert_of_mem
        apply Finset.mem_filter.mpr
        exact ⟨ih.mpr ⟨L,R,tail,fun y h=>guard y (by simp [h])⟩,guard x (by simp)⟩

theorem frontier_append (a b : List Int) (v : Int) :
    v∈frontier (a++b) ↔ v∈frontier a ∨ (v∈frontier b ∧ ∀x∈a,x<v) := by
  induction a with
  | nil => simp [frontier]
  | cons x a ih => simp [frontier,high,ih];tauto

theorem frontier_r_witness (xs : List Int) (v : Int) :
    v∈frontier xs.reverse ↔ ∃L R : List Int,xs=L++v::R ∧ ∀x∈R,x<v := by
  rw [frontier_witness]
  constructor
  · rintro ⟨l,r,eq,guard⟩
    refine ⟨r.reverse,l.reverse,?_,by simpa using guard⟩
    simpa [List.append_assoc] using congrArg List.reverse eq
  · rintro ⟨l,r,rfl,guard⟩
    exact ⟨r.reverse,l.reverse,by simp [List.append_assoc],by simpa using guard⟩

private theorem fold_lt (b v : Int) (L : List Int) :
    L.foldl max b<v ↔ b<v ∧ ∀x∈L,x<v := by
  induction L generalizing b with
  | nil => simp
  | cons x L ih => simp [ih,max_lt_iff,and_assoc]

/-- An old opposing-end strict record that disappears on a genuine
one-sided scan was among that scan's selected old labels. -/
theorem opposite_loss (s b : Int) (xs : List Int) :
    frontier xs.reverse \ frontier (scanFrom s b xs).reverse ⊆ high (frontier xs) b := by
  intro v hv
  obtain ⟨hmem,gone⟩:=Finset.mem_sdiff.mp hv
  obtain ⟨L,R,rfl,guard⟩:=(frontier_r_witness _ _).mp hmem
  by_cases hit : L.foldl max b<v
  · obtain ⟨base,inside⟩:=(fold_lt ..).mp hit
    exact Finset.mem_filter.mpr ⟨(frontier_witness ..).mpr ⟨L,R,rfl,inside⟩,base⟩
  · exfalso;apply gone
    apply (frontier_r_witness ..).mpr
    refine ⟨scanFrom s b L,R,?_,guard⟩
    rw [DequeSplit.scan_append]
    simp [scanFrom,hit,scanFrom_le s (L.foldl max b) R (fun x mem=>by have := guard x mem;omega)]

theorem inserted_loss (t : Int) (L : List Int) (x : Int) (R : List Int)
    (fresh : Below t (L++x::R)) :
    (frontier (L++x::R).reverse \ frontier (searchRow t L x R).reverse).card ≤
      (searchRow t L x R).count t := by
  let losses:=frontier (L++x::R).reverse \ frontier (searchRow t L x R).reverse
  have sub : losses ⊆ insert x (high (frontier L.reverse) x ∪ high (frontier R) x) := by
    intro v hv
    obtain ⟨before,after⟩:=Finset.mem_sdiff.mp hv
    have strip : (L++x::R).reverse=R.reverse++x::L.reverse := by simp [List.append_assoc]
    rw [strip,frontier_append] at before
    rcases before with fromR|⟨fromL,_⟩
    · have lost : v∉frontier (scanFrom t x R).reverse := by
        intro survivor;apply after
        have eq : (searchRow t L x R).reverse=(scanFrom t x R).reverse++t::(scanFrom t x L.reverse):=by
          simp [searchRow,List.append_assoc]
        rw [eq,frontier_append];exact Or.inl survivor
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (opposite_loss t x R (Finset.mem_sdiff.mpr ⟨fromR,lost⟩)))
    · rcases Finset.mem_insert.mp fromL with hx|hh
      · exact Finset.mem_insert.mpr (Or.inl hx)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hh)
  have raw:=Finset.card_le_card sub
  have bounds:=Finset.card_insert_le x (high (frontier L.reverse) x ∪ high (frontier R) x)
  have both:=Finset.card_union_le (high (frontier L.reverse) x) (high (frontier R) x)
  have lf : Below t L.reverse:=by intro v m;apply fresh; exact List.mem_append_left _ (List.mem_reverse.mp m)
  have rf : Below t R:=by intro v m;apply fresh; exact List.mem_append_right _ (List.mem_cons_of_mem _ m)
  have lfee:=scan_count L.reverse x t lf
  have rfee:=scan_count R x t rf
  change losses.card≤_
  simp only [searchRow,List.count_append,List.count_reverse,List.count_cons_self]
  omega

#print axioms inserted_loss
end DequeSplit.PassiveFrontier
