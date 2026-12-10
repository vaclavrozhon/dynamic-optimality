module
public import SplayLaminar.Certified
import all Solution.Ackermann
@[expose] public section
namespace SplayLaminar
open SplayTree Solution.Ackermann
theorem positive_diagonal (x : Nat) : 1≤alpha0 x ∧ rank x+1≤alpha0 x := by
  have pos : 1≤alpha0 x:=(invAck_spec x).1
  have small : rank x≤alpha0 x-1:=rank_le_alpha0 x
  exact ⟨pos,by omega⟩
theorem doubled_diagonal (n : Nat) : alpha0 (2*n+1)≤alpha0 n+2 := by
  have cap : n≤ackermann (alpha0 n) 1 := (invAck_spec n).2.1
  have pos : 1≤alpha0 n:=(invAck_spec n).1
  have first:=ack_col1_double (alpha0 n) pos
  have second:=ack_col1_double (alpha0 n+1) (by omega)
  apply (invAck_galois _ (alpha0 n+2) (by omega)).2
  change 2*n+1≤ackermann (alpha0 n+1+1) 1
  have lower:=ack_ge_two_mul (alpha0 n) 1 (by decide)
  omega
end SplayLaminar
