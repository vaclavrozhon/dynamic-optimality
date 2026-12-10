import Geometry.SplitBlocks

namespace DequeSplit
open DequeHeights
namespace Tree

/-- Contiguous block sizes along the chosen path, listed in key order. -/
def widths : Tree → List Nat
  | .nil => []
  | .node l _ true r => (l.size+1)::r.widths
  | .node l _ false r => l.widths++[r.size+1]

@[simp] theorem widths_sum (T : Tree) : T.widths.sum=T.size := by
  induction T with
  | nil => rfl
  | node l s dir r ih jh => cases dir <;> simp [widths,size,ih,jh] <;> omega

theorem widths_pos (T : Tree) : ∀w∈T.widths,0<w := by
  induction T with
  | nil => simp [widths]
  | node l s dir r ih jh => cases dir with
    | false => intro w hw; simp only [widths,List.mem_append,List.mem_singleton] at hw; rcases hw with m|eq; exact ih w m; omega
    | true => simpa [widths] using jh

end Tree

def cut : List Nat → List Int → Blocks
  | [],_ => []
  | w::ws,xs => xs.take w :: cut ws (xs.drop w)

theorem cut_spec (ws : List Nat) (xs : List Int) (h : xs.length=ws.sum) :
    sizes (cut ws xs)=ws ∧ (cut ws xs).flatten=xs := by
  induction ws generalizing xs with
  | nil => simp [cut,sizes] at h ⊢; exact h
  | cons w ws ih =>
    simp only [List.sum_cons] at h
    have next := ih (xs.drop w) (by simp [h])
    have le : w≤xs.length := by omega
    simpa [cut,sizes,Nat.min_eq_left le,next.2] using next.1

structure Fits (T : Tree) (cs : Blocks) : Prop where
  lengths : sizes cs=T.widths

theorem Fits.non {T cs} (h : Fits T cs) : ∀c∈cs,c≠[] := by
  intro c mem eq
  have m : c.length∈sizes cs := List.mem_map_of_mem mem
  rw [h.lengths] at m
  have := T.widths_pos _ m
  simp [eq] at this

theorem Fits.length {T cs} (h : Fits T cs) : cs.flatten.length=T.size := by
  simpa [sizes,List.length_flatten] using congrArg List.sum h.lengths

theorem Fits.num {T cs} (h : Fits T cs) : cs.length≤T.size := by
  rw [←h.length]
  have nz := h.non
  clear h
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := List.length_pos_iff.mpr (nz c (by simp))
    have hn : ∀d∈cs,d≠[] := fun d m=>nz d (by simp [m])
    have rest := ih hn
    simp only [List.length_cons,List.flatten_cons,List.length_append]; omega

theorem Fits.up {T cs} (h : Fits T cs) (s b : Int) : Fits T (DequeSplit.up s b cs) :=
  ⟨by rw [sizes_up,h.lengths]⟩

theorem Fits.down {T cs} (h : Fits T cs) (s b : Int) : Fits T (DequeSplit.down s b cs) :=
  ⟨by rw [sizes_down,h.lengths]⟩

/-- A packing exists for every initial profile of the right dimension. -/
theorem pack_exists (T : Tree) (xs : List Int) (n : xs.length=T.size) :
    ∃cs : Blocks,Fits T cs ∧ cs.flatten=xs := by
  obtain ⟨a,b⟩ := cut_spec T.widths xs (by simpa using n)
  exact ⟨_,⟨a⟩,b⟩

theorem left_shape {l r s cs} (h : Fits (.node l s true r) cs) :
    ∃ L x rs, cs=(L++[x])::rs ∧ L.length=l.size ∧ Fits r rs := by
  cases cs with
  | nil => have eq := h.lengths; simp [sizes,Tree.widths] at eq
  | cons c cs =>
    have e := h.lengths
    simp only [sizes,List.map_cons,Tree.widths,List.cons.injEq] at e
    have non : c.reverse≠[] := by simpa using h.non c (by simp)
    cases eq : c.reverse with
    | nil => contradiction
    | cons x revL =>
      have orig := congrArg List.reverse eq
      simp only [List.reverse_reverse,List.reverse_cons] at orig
      have len := e.1; rw [orig] at len
      exact ⟨revL.reverse,x,cs,by rw [orig],by simpa using len,⟨e.2⟩⟩

theorem right_shape {l r s cs} (h : Fits (.node l s false r) cs) :
    ∃ ls x R, cs=ls++[x::R] ∧ Fits l ls ∧ R.length=r.size := by
  have e := congrArg List.reverse h.lengths
  change (cs.map List.length).reverse=(l.widths++[r.size+1]).reverse at e
  rw [←List.map_reverse,List.reverse_append] at e
  cases eq : cs.reverse with
  | nil => simp [eq] at e
  | cons c rest =>
    simp [eq] at e
    have hlen := e.1
    cases c with
    | nil => simp at hlen
    | cons x R =>
      have orig := congrArg List.reverse eq
      simp only [List.reverse_reverse,List.reverse_cons] at orig
      refine ⟨rest.reverse,x,R,orig,⟨?_⟩,by simpa using hlen⟩
      simpa [sizes,List.map_reverse] using congrArg List.reverse e.2

end DequeSplit
