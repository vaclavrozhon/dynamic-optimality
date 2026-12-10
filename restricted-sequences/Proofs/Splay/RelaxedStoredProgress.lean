import Splay.RelaxedCohortFollow
import Splay.RelaxedObservation

/-! A center that wins while both observed endpoints are still members
of the same released contiguous block necessarily retires a member of
that block. It cannot turn an idle matching row into a lag coupon. -/
namespace DequeSplay.Relaxed.Cohort
open Forest
variable {κ : Nat}

theorem matched_inside {H : Trace κ} {t c z y : Nat} {xs : List Nat}
    (v : t<H.n) (loc : Place (H.atTime t) xs) (mc : c∈xs) (mz : z∈xs) (cz : c<z)
    (win : H.Capture t c y) : y∈xs := by
  have ord:=H.ordered _ (Nat.le_of_lt v)
  have pair:=H.capture_path win
  obtain ⟨cr,yr,cy,_⟩:=pair.interior ord
  cases loc with
  | parked p K front post owner path=>
    exact (root_not_below ord owner (root_mem (by rw [path];simp [mc])) cr).elim
  | active front post path=>
    have zr : z∈(H.atTime t).roots := by rw [path];simp [mz]
    have yEnd : y≤z := Nat.le_of_not_lt (fun zy=>H.consecutive_seals pair (Nat.le_refl _)
      (Nat.le_of_lt v) (H.live_before_death (Nat.le_of_lt v) (root_mem cr)) cz zy zr)
    have all:=DequeSplay.Cohort.roots_sorted ord
    rw [path] at yr all
    obtain ⟨inside,_,beforePost⟩:=List.pairwise_append.mp all
    obtain ⟨_,_,before⟩:=List.pairwise_append.mp inside
    rcases List.mem_append.mp yr with earlier|later
    · rcases List.mem_append.mp earlier with early|keep
      · have:=before _ early _ mc;omega
      · exact keep
    · have:=beforePost _ (List.mem_append_right _ mz) _ later;omega

theorem Motion.win_shrinks {H : Trace κ} {t c z y : Nat} {xs ys : List Nat}
    (v : t<H.n) (loc : Place (H.atTime t) xs)
    (motion : Motion κ t (H.op t) (H.atTime t) (H.atTime (t+1)) (H.pairs t) xs ys)
    (mc : c∈xs) (mz : z∈xs) (cz : c<z) (win : H.Capture t c y) : ys.length<xs.length := by
  have seen := matched_inside v loc mc mz cz win
  have gone : y∉ys := fun keep => ((motion.kept_clean v loc keep).2 c) win
  by_contra wrong
  have eq:=motion.subset.eq_of_length (by have := motion.subset.length_le;omega)
  exact gone (eq ▸ seen)

end DequeSplay.Relaxed.Cohort
