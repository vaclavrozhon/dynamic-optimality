import Splay.PathRankedReduction
import Splay.PathRank

/-! Literal ordinary static Splay on full endpoint-removal permutations. The
physical dictionary remains fixed throughout, including all previously visited
keys. The two auxiliary executions have four permitted holes per near row. -/
namespace DequeSplay.StaticPath
open SplaySearch Relaxed
variable {α : Type} [LinearOrder α]

theorem actual_path_reduction (T : BinaryTree α) (bst : T.IsBST) {w : List (End×α)}
    (peels : Peel T.toKeyList w) (full : w.length=T.toKeyList.length) :
    ∃L R : Relaxed.Trace 4, L.n+R.n≤62*T.toKeyList.length ∧
      visits T w≤2*(L.cost+R.cost)+12*T.toKeyList.length ∧
      (∀t<L.n,∀x,L.op t≠.pushMax x) ∧ (∀t<R.n,∀x,R.op t≠.pushMax x) := by
  obtain ⟨U,v,ord,ranks,access,sameLen,sameVisit⟩:=normalize_path T bst peels
  have keys : U.toKeyList.length=T.toKeyList.length := by simp [ranks]
  obtain ⟨L,R,clock,price,left,right⟩:=ranked_reduction U ord v access (by omega) (by rwa [keys])
  exact ⟨L,R,by rwa [keys] at clock,by rwa [←sameVisit,←keys],left,right⟩

theorem path_linear_of_relaxed {C : Nat}
    (bound : ∀H : Relaxed.Trace 4,(∀t<H.n,∀x,H.op t≠.pushMax x)→H.cost≤C*H.n)
    (T : BinaryTree α) (bst : T.IsBST) {w : List (End×α)}
    (peels : Peel T.toKeyList w) (full : w.length=T.toKeyList.length) :
    visits T w≤(124*C+12)*T.toKeyList.length := by
  obtain ⟨L,R,clock,price,left,right⟩:=actual_path_reduction T bst peels full
  have cost : L.cost+R.cost≤C*(L.n+R.n) := by
    rw [Nat.mul_add];exact Nat.add_le_add (bound L left) (bound R right)
  calc visits T w ≤ 2*(C*(62*T.toKeyList.length))+12*T.toKeyList.length :=
          price.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (cost.trans (Nat.mul_le_mul_left _ clock))) _)
       _ = _ := by ring

end DequeSplay.StaticPath
