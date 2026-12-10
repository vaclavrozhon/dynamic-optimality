import SplaySplit.LoggedRun

/-! Composition of independent genuine split runs preserves the full
physical row log and all native counters. Untouched components can be
carried throughout an execution, including empty completed components. -/
namespace SplaySplit
noncomputable section
namespace LoggedRun

theorem reorder {t F G rows m a z L first}
    (run : LoggedRun t F rows m a z L first) (perm : G.Perm F) :
    LoggedRun t G rows m a z L first := by
  cases run with
  | stop => exact .stop _ _
  | split t x c l r F rest rows m a z L first positive fresh present result choose next =>
    exact .split t x c l r G rest rows m a z L first positive fresh present result
      (perm.trans choose) next

theorem carry {t F rows m a z L first}
    (run : LoggedRun t F rows m a z L first) (extra : List Component) :
    LoggedRun t (F ++ extra) rows m a z L first := by
  induction run with
  | stop => exact .stop _ _
  | split t x c l r F rest rows m a z L first positive fresh present result choose next ih =>
    exact .split t x c l r (F ++ extra) (rest ++ extra) rows m a z L first
      positive fresh present result (choose.append_right extra) ih

theorem append {t F rows m a z L first}
    (run : LoggedRun t F rows m a z L first) :
    ∀ {G later p b w M nextFirst}, LoggedRun (t + m) G later p b w M nextFirst →
      LoggedRun t (F ++ G) (rows ++ later) (m + p) (a + b) (z + w) (L + M) (first + nextFirst) := by
  induction run with
  | stop t F =>
    intro G later p b w M nextFirst tail
    have carried := tail.carry F
    have reordered := carried.reorder (List.perm_append_comm : (F ++ G).Perm (G ++ F))
    simpa only [Nat.add_zero, Nat.zero_add, List.nil_append] using reordered
  | split t x c l r F rest rows m a z L first positive fresh present result choose next ih =>
    intro G later p b w M nextFirst tail
    have tail' : LoggedRun ((t + 1) + m) G later p b w M nextFirst := by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using tail
    have combined := ih tail'
    have prefixed := LoggedRun.split t x c l r (F ++ G) (rest ++ G)
      (rows ++ later) (m + p) (a + b) (z + w) (L + M) (first + nextFirst)
      positive fresh present result (choose.append_right G) combined
    simpa only [List.cons_append, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using prefixed

end LoggedRun
end
end SplaySplit
#print axioms SplaySplit.LoggedRun.append
