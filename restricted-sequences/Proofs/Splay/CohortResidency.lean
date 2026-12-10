import Splay.CohortRealRounds
import Splay.AllAgeCases

/-! A still-live physical child continues on any tracked subrun containing
its release exactly as long as it is neither promoted nor recaptured. -/
namespace DequeSplay.Cohort
open Forest

theorem Motion.clean_kept {H : Trace} {t : Nat} {xs ys : List Nat} {z : Nat}
    (valid : t<H.n) (m : Motion t (H.op t) (H.atTime t) xs ys)
    (old : z∈xs) (alive : t<z) (nf : ¬(H.op t).Far z)
    (nc : ∀p,¬H.Capture t p z) : z∈ys := by
  cases m with
  | quiet _ => exact old
  | steal rem y cut =>
    rcases List.mem_append.mp old with h|h
    · exact h
    · obtain rfl := List.mem_singleton.mp h
      exact (nf (.inl cut)).elim
  | round pre xs post pop path =>
    have real := H.step t valid
    rw [pop] at real
    obtain ⟨_,kids,rest,start,_⟩ := real.next_pop
    have root : z∈(H.atTime t).roots := by rw [path]; simp [old]
    rw [start] at root
    have restMem : z∈rest.roots := (List.mem_cons.mp root).resolve_left (by omega)
    have full : z∈keep false (H.atTime t).roots := by
      rw [start]
      change z∈keep true rest.roots
      rcases alive_or_first_or_loss true rest.roots restMem with k|boundary|⟨q,edge⟩
      · exact k
      · simp [trimHead] at boundary
      · exact (nc q (by simpa [Trace.Capture,Trace.pairs,pop,start,match_real] using edge)).elim
    rw [path,keep_append,keep_append] at full
    have sorted := roots_sorted (H.ordered t (by omega)); rw [path] at sorted
    obtain ⟨front,_,toPost⟩ := List.pairwise_append.mp sorted
    have toBlock := (List.pairwise_append.mp front).2.2
    rcases List.mem_append.mp full with h|r
    · rcases List.mem_append.mp h with l|l
      · exact (Nat.lt_irrefl z (toBlock z ((keep_sublist _ _).subset l) z old)).elim
      · exact l
    · exact (Nat.lt_irrefl z (toPost z (List.mem_append_right _ old) z ((keep_sublist _ _).subset r))).elim

theorem Follow.kept_of_clean {H s seed} (F : Follow H s seed) {u v z : Nat}
    (beginning : s≤u) (uv : u≤v) (endT : v≤H.n) (future : v≤z)
    (initial : z∈F.members u)
    (clean : ∀t,u≤t→t<v→¬(H.op t).Far z ∧ ∀p,¬H.Capture t p z) :
    z∈F.members v :=
  interval_induction (P:=fun t=>z∈F.members t) uv initial (by
    intro t ut tv held
    obtain ⟨nf,nc⟩ := clean t ut tv
    exact (F.next t (by omega) (by omega)).clean_kept (by omega) held (by omega) nf nc)

theorem Follow.of_resident {H : Trace} (r : H.Receipt) {seed : List Nat}
    (F : Follow H (r.donor+1) seed) (initial : r.target∈seed) {row : Nat}
    (atRow : r.residentAt row) (alive : row≤r.target) : r.target∈F.members row := by
  apply F.kept_of_clean (u:=r.donor+1) (by omega) (by have := atRow.1; omega) atRow.2.1 alive
  · simpa [F.initial] using initial
  · intro t lo hi; exact atRow.2.2 t (by omega) hi

end DequeSplay.Cohort
