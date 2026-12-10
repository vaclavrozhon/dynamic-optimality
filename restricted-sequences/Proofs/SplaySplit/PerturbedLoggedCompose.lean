import SplaySplit.PerturbedLoggedRun

/-! Composition of independent genuine split runs preserves the full
physical row log and all native counters. Untouched components can be
carried throughout an execution, including empty completed components. -/
namespace SplaySplit.Perturbed
noncomputable section
namespace LoggedRun

theorem reorder {t F G rows m a z R L first}
    (run : LoggedRun t F rows m a z R L first) (perm : G.Perm F) :
    LoggedRun t G rows m a z R L first := by
  cases run with
  | stop => exact .stop _ _
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next =>
    exact .split t x c p l r G rest rows m a z R L first positive fresh present path result
      (perm.trans choose) next

theorem carry {t F rows m a z R L first}
    (run : LoggedRun t F rows m a z R L first) (extra : List TrackedComponent) :
    LoggedRun t (F ++ extra) rows m a z R L first := by
  induction run with
  | stop => exact .stop _ _
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    exact .split t x c p l r (F ++ extra) (rest ++ extra) rows m a z R L first
      positive fresh present path result (choose.append_right extra) ih

theorem append {t F rows m a z R L first}
    (run : LoggedRun t F rows m a z R L first) :
    ∀ {G later laterCount b w S M nextFirst}, LoggedRun (t + m) G later laterCount b w S M nextFirst →
      LoggedRun t (F ++ G) (rows ++ later) (m + laterCount) (a + b) (z + w) (R + S) (L + M) (first + nextFirst) := by
  induction run with
  | stop t F =>
    intro G later laterCount b w S M nextFirst tail
    have carried := tail.carry F
    have reordered := carried.reorder (List.perm_append_comm : (F ++ G).Perm (G ++ F))
    simpa only [Nat.add_zero, Nat.zero_add, List.nil_append] using reordered
  | split t x c p l r F rest rows m a z R L first positive fresh present path result choose next ih =>
    intro G later laterCount b w S M nextFirst tail
    have tail' : LoggedRun ((t + 1) + m) G later laterCount b w S M nextFirst := by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using tail
    have combined := ih tail'
    have prefixed := LoggedRun.split t x c p l r (F ++ G) (rest ++ G)
      (rows ++ later) (m + laterCount) (a + b) (z + w) (R + S) (L + M) (first + nextFirst)
      positive fresh present path result (choose.append_right G) combined
    simpa only [List.cons_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using prefixed

end LoggedRun
end
end SplaySplit.Perturbed
#print axioms SplaySplit.Perturbed.LoggedRun.append
