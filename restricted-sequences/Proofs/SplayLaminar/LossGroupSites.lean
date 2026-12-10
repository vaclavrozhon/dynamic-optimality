import SplayLaminar.LossGroupedRuns
import SplayLaminar.LossSampleGrouped

/-! A rank-ordered receipt census, independent of the search algorithm.
A site is determined by its group, emitting row and receiving label. -/
namespace SplayLossRuns
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {S G : Type*} [DecidableEq S] [DecidableEq G]

theorem group_sites (sites : Finset S) (wins : Finset (Nat×S))
    (grp : S→G) (row rank label : S→Nat)
    (agree : ∀i∈sites,∀j∈sites,grp i=grp j → rank i=rank j → label i=label j)
    (order : NoGroupedAlternation sites grp rank label)
    (unique : ∀i∈sites,∀j∈sites,grp i=grp j → row i=row j → label i=label j → i=j)
    (bracket : ∀i∈sites,∀j∈sites,∀k∈sites,∀v∈sites,
      grp i=grp j → grp k=grp j → grp v=grp j →
      row i=row j → row k=row j → label j=label v → row j<row v →
      rank i<rank v → rank v<rank k → (row j,v)∈wins)
    (q:Nat) (hq:0<q) :
    q*sites.card ≤ 2*q*(sites.image (fun s=>(grp s,row s))).card +
      2*(q*q)*(sites.image (fun s=>(grp s,label s))).card + wins.card := by
  let col := compressed sites grp rank label
  have equalLabel {i j:S} (im:i∈sites) (jm:j∈sites)
      (g:grp i=grp j) (eq:col i=col j) : label i=label j := by
    have xx:=name_mem (g:=grp) (x:=rank) im
    have xi : rank i ∈ names sites grp rank (grp j) := g ▸ xx
    have same : code (names sites grp rank (grp j)) (labels sites grp rank label (grp j)) (rank i)
       = code (names sites grp rank (grp j)) (labels sites grp rank label (grp j)) (rank j) := by
      simpa only [col,compressed,g] using eq
    have result:=code_label (no_alternation_at agree order _) xi (name_mem jm) same
    rw [←g] at result
    exact (label_at agree im).symm.trans (result.trans (g ▸ label_at agree jm))
  have before {i j:S} (same:grp i=grp j) (lt:col i<col j) : rank i<rank j := by
    by_contra! no
    exact (Nat.not_le_of_gt lt) (by
      simpa only [col,compressed,same] using
        code_mono (names sites grp rank (grp j)) (labels sites grp rank label (grp j)) no)
  have est:=SplayLossSample.grouped sites wins grp row col (fun u=>grp u.2) Prod.fst
    (fun u=>row u.2) (fun u=>col u.2) (by
      intro i im j jm eq
      obtain ⟨g,eq⟩:=Prod.mk.inj eq
      obtain ⟨r,c⟩:=Prod.mk.inj eq
      exact unique i im j jm g r (equalLabel im jm g c)) (by
      intro i im j jm k km v vm gi gk gv ri rk jv rv ij jk
      have lv:=equalLabel jm vm gv.symm jv
      have pv:col i<col v := ij.trans_eq jv
      have vk:col v<col k := jv ▸ jk
      have wm:=bracket i im j jm k km v vm gi gk gv ri rk lv rv
        (before (gi.trans gv.symm) pv) (before (gv.trans gk.symm) vk)
      exact ⟨(row j,v),wm,gv,rfl,rfl,rfl⟩) q hq
  have columns:=compressed_card sites grp rank label agree
  exact est.trans (by dsimp only [col]; nlinarith only [Nat.mul_le_mul_left (q*q) columns])
end
end SplayLossRuns
#print axioms SplayLossRuns.group_sites
