import SplayLaminar.GapProtected
import SplayLaminar.GapFarColors
import SplayLaminar.SummableLinear

/-! A finite ordered arm with an arbitrary fixed sparse set of key names.
The physical losses on that set are bounded by its marked gap cardinality,
projected singletons, and the number of genuine fine colors per far prefix. -/
namespace SplayLaminar.GapProjection
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayLaminar.ArmWord

/-- The two counters are projected running fees and original losses on the
selected names, respectively. A passive splice incurs no stored fee. -/
inductive SparseArm (Z S : Finset Nat) (cap : Nat) : Tree→Tree→Nat→Nat→Prop
  | stop (s : Tree) : SparseArm Z S cap s s 0 0
  | passive (m : NearMatch) (zero : m.pairs=0) {t : Tree} {q d : Nat}
      (tail : SparseArm Z S cap m.after t q d) : SparseArm Z S cap m.before t q d
  | near (m : NearMatch) (src : m.sourceName∈S)
      (cover : Covers Z S (m.before.inorder++[cap])) {t : Tree} {q d : Nat}
      (tail : SparseArm Z S cap m.after t q d) :
      SparseArm Z S cap m.before t (1+nearSingles Z cap m+q) (trackedLosses S m+d)
  | far (m : Matching) (ord : m.before.Ordered) {t : Tree} {q d : Nat}
      (tail : SparseArm Z S cap m.after t q d) :
      SparseArm Z S cap m.before t (((farNames m).map (fineColor Z)).toFinset.card+q) d

theorem SparseArm.project {Z S : Finset Nat} {cap : Nat} (mark : cap∈Z)
    {u v : Tree} {fee value : Nat} (s : SparseArm Z S cap u v fee value) :
    ∃q d,History (shape Z cap u) (shape Z cap v) q d ∧
      q + (shape Z cap v).inorder.length ≤ (shape Z cap u).inorder.length+fee ∧ value≤d := by
  induction s with
  | stop a => exact ⟨0,0,.nil _,by omega,by omega⟩
  | passive m z _ ih =>
    obtain ⟨p,c,cost⟩:=passive_step m mark z
    obtain ⟨q,d,run,prior,covered⟩:=ih
    exact ⟨p+q,d,by simpa using c.append run,by omega,covered⟩
  | near m src cover _ ih =>
    obtain ⟨marked,base⟩:=eligible_base m cap cover src
    have step:=near_step m marked base
    obtain ⟨q,d,run,prior,covered⟩:=ih
    have size:=step.size
    have localLoss:=protected_losses m cap cover
    refine ⟨_,_,step.append run,?_,Nat.add_le_add localLoss covered⟩
    split_ifs <;> omega
  | far m ord _ ih =>
    have step:=far_step m mark
    obtain ⟨q,d,run,prior,covered⟩:=ih
    have size:=step.size
    have price:=far_fine_colors Z m ord
    exact ⟨_,d,by simpa using step.append run,by omega,covered⟩

theorem SparseArm.bound {Z S : Finset Nat} {cap C : Nat} (uniform : Summable C)
    (mark : cap∈Z) {u v : Tree} {fee value : Nat} (s : SparseArm Z S cap u v fee value)
    (ord : (u.inorder++[cap]).Pairwise (·<·)) : value≤8*C*(2*Z.card+fee) := by
  obtain ⟨q,d,run,invoice,loss⟩:=s.project mark
  have work:=run.bound uniform (ordered_shape mark ord)
  have cardinal:=size_shape (Z:=Z) (ord.imp (fun h=>Nat.ne_of_lt h))
  apply loss.trans (work.trans _)
  exact Nat.mul_le_mul_left _ (by omega)

theorem sparse_uniform : ∃C : Nat,∀(Z S : Finset Nat) (cap : Nat), cap∈Z →
    ∀(u v : Tree) (fee value : Nat), SparseArm Z S cap u v fee value →
      (u.inorder++[cap]).Pairwise (·<·) → value≤C*(2*Z.card+fee) := by
  obtain ⟨c,law⟩:=summable
  exact ⟨8*c,fun _ _ _ m _ _ _ _ s o=>s.bound law m o⟩

#print axioms SparseArm.project
#print axioms sparse_uniform
end SplayLaminar.GapProjection
