import Splay.RelaxedEncounter
import Splay.CohortObserve

/-! A physical root list with unselected names between its marked endpoints
seals the entire open interval against every selected key. This statement
holds on the original trace; the coloring never projects the forest. -/
namespace DequeSplay.Relaxed.Trace
open Forest
variable {κ : Nat}

structure Buffered (H : Trace κ) where
  donor : Nat
  target : Nat
  date : Nat
  seen : Nat
  buffer : List Nat
  position : ∃ pre post, (H.atTime seen).roots=pre++donor::(buffer++target::post)
  tag : H.Tag seen target date
  valid : seen<H.n
  paid : H.pairs seen≠[]

namespace Buffered
variable {H : Trace κ}

theorem roots (a : H.Buffered) :
    a.donor∈(H.atTime a.seen).roots ∧ a.target∈(H.atTime a.seen).roots := by
  obtain ⟨pre,post,h⟩:=a.position
  rw [h]; simp

private theorem segment_order {s : Forest} (ordered : s.Ordered) {pre mid post : List Nat}
    {p z : Nat} (eq : s.roots=pre++p::(mid++z::post)) :
    p<z ∧ ∀u∈mid,p<u := by
  have ord:=DequeSplay.Cohort.roots_sorted ordered
  rw [eq] at ord
  have tail:=(List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  exact ⟨tail z (by simp),fun i m=>tail i (by simp [m])⟩

theorem buffer_between (a : H.Buffered) {x : Nat} (mem : x∈a.buffer) :
    a.donor<x ∧ x<a.target := by
  obtain ⟨pre,post,h⟩:=a.position
  have ord:=DequeSplay.Cohort.roots_sorted (H.ordered _ a.valid.le)
  rw [h] at ord
  have h1:=List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
  exact ⟨h1.1 _ (by simp [mem]),(List.pairwise_append.mp h1.2).2.2 _ mem _ (by simp)⟩

theorem afterDonor (a : H.Buffered) : a.donor<a.target := by
  obtain ⟨_,_,eq⟩:=a.position
  exact (segment_order (H.ordered _ a.valid.le) eq).1

theorem alive (a : H.Buffered) : a.seen≤a.donor :=
  H.live_before_death a.valid.le (root_mem a.roots.1)

theorem before (a : H.Buffered) : a.date<a.donor := a.tag.1.trans_le a.alive

theorem global (a : H.Buffered) : (H.atTime (a.date+1)).Global a.target :=
  (H.step _ (a.tag.1.trans a.valid)).root_after a.tag.2.1

def Kept (a : H.Buffered) (black : Nat→Prop) :=
  black a.donor ∧ black a.target ∧ ∀w∈a.buffer,¬black w

private theorem segment_seals {s t limit y z : Nat} (mid : List Nat)
    (pre post : List Nat) (c : Nat)
    (position : (H.atTime s).roots=pre++c::(mid++z::post))
    (st : s≤t) (tv : t≤H.n) (early : t≤limit) (lc : limit≤c)
    (before : c<y) (after : y<z) (older : ∀w∈mid,limit≤w) (different : y∉mid) :
    y∉(H.atTime t).roots := by
  induction mid generalizing pre c with
  | nil =>
    exact H.consecutive_seals (DequeSplay.Cohort.consecutive_of_spine (by simpa using position))
      st tv (early.trans lc) before after
  | cons d rest ih =>
    by_cases yd : y<d
    · exact H.consecutive_seals (DequeSplay.Cohort.consecutive_of_spine (by simpa using position))
        st tv (early.trans lc) before yd
    · have ne : y≠d:=fun eq=>different (by simp [eq])
      exact ih (pre++[c]) d (by simpa [List.append_assoc] using position)
        (older _ (by simp)) (by omega) (fun w m=>older w (by simp [m]))
        (fun m=>different (by simp [m]))

theorem black_seal (a : H.Buffered) {black : Nat→Prop} (keep : a.Kept black)
    {t y : Nat} (time : a.seen≤t) (tv : t≤H.n) (early : t≤a.donor)
    (cy : a.donor<y) (yz : y<a.target) (byName : black y) :
    y∉(H.atTime t).roots := by
  obtain ⟨pre,post,eq⟩:=a.position
  have ord:=(segment_order (H.ordered _ a.valid.le) eq).2
  exact segment_seals a.buffer pre post a.donor eq time tv early le_rfl cy yz
    (fun w m=>(ord w m).le) (fun m=>keep.2.2 y m byName)

theorem flank (a b : H.Buffered) {black : Nat→Prop} (ka : a.Kept black) (kb : b.Kept black)
    (rank : a.donor<b.donor) (dates : a.date<b.date) (old : b.date<a.donor) : a.target≤b.target := by
  by_cases overlap : b.date<a.seen
  · exact (H.below_later_tag a.valid.le a.tag dates overlap b.tag.2.1
      (by have := a.alive;have :=b.afterDonor;omega) a.roots.2).le
  · exact Nat.le_of_not_gt (fun crossed=>a.black_seal ka (by omega)
      (by have :=b.tag.1;have :=b.valid;omega) (by omega)
      (rank.trans b.afterDonor) crossed kb.2.1 b.global.visible)

theorem straddles (a b : H.Buffered) {black : Nat→Prop} (ka : a.Kept black) (kb : b.Kept black)
    (rank : a.donor<b.donor) (dates : a.date<b.date) (inside : b.donor<a.target)
    : a.donor<b.seen := by
  by_contra bad
  by_cases order : a.seen≤b.seen
  · exact a.black_seal ka order b.valid.le (by omega) rank inside kb.1 b.roots.1
  · have first : b.seen≤a.seen:=by omega
    have targets:=H.below_later_tag a.valid.le a.tag dates (b.tag.1.trans_le first)
      b.tag.2.1 (by have :=a.alive;have :=b.afterDonor;omega) a.roots.2
    exact b.black_seal kb first a.valid.le (a.alive.trans rank.le) inside targets ka.2.1 a.roots.2

private theorem segment_last {s : Forest} (ord : s.Ordered) {pre post : List Nat}
    (mid : List Nat) (c z : Nat) (eq : s.roots=pre++c::(mid++z::post)) :
    ∃u,c≤u ∧ s.Consecutive u z := by
  induction mid generalizing pre c with
  | nil => exact ⟨c,le_rfl,DequeSplay.Cohort.consecutive_of_spine (by simpa using eq)⟩
  | cons d tail ih =>
    obtain ⟨u,du,actual⟩:=ih (pre:=pre++[c]) d (by simpa [List.append_assoc] using eq)
    exact ⟨u,((segment_order ord eq).2 d (by simp)).le.trans du,actual⟩

theorem physical_last (a : H.Buffered) : ∃e:H.Encounter,e.target=a.target ∧ e.date=a.date ∧ a.donor≤e.donor := by
  obtain ⟨pre,post,eq⟩:=a.position
  obtain ⟨u,cu,edge⟩:=segment_last (H.ordered _ a.valid.le) a.buffer a.donor a.target eq
  exact ⟨⟨u,a.target,a.date,a.seen,edge,a.tag,a.valid.le⟩,rfl,rfl,cu⟩

end Buffered
end DequeSplay.Relaxed.Trace
