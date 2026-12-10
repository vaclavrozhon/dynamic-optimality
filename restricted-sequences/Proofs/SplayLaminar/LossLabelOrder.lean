import SplayLaminar.LossGroupedRuns

/-! At one snapshot, nested recipient labels have at most two runs per label.
Only strict intervening ranks are needed in the no-contact condition. -/
namespace SplayLossRuns
open Finset
noncomputable section
variable {S G : Type*} [DecidableEq S] [DecidableEq G]

theorem no_grouped_crossing (sites:Finset S) (grp:S→G) (rank label donor receipt source:S→Nat)
    (cut:G→Nat) (lower upper:Nat→Nat) (inside:Nat→Nat→Prop) (hasLeft:G→Bool)
    (snap:∀i∈sites,donor i<cut (grp i) ∧ cut (grp i)≤receipt i)
    (life:∀i∈sites,lower (label i)≤receipt i ∧ receipt i<upper (label i))
    (mem:∀i∈sites,inside (label i) (rank i))
    (convex:∀i∈sites,∀j∈sites,∀k∈sites,label i=label k →
      rank i<rank j → rank j<rank k → inside (label i) (rank j))
    (nested:∀i∈sites,∀j∈sites,label i≠label j → inside (label i) (rank j) →
      upper (label i)≤lower (label j) ∨ upper (label j)≤lower (label i))
    (face:∀i∈sites,∀ x,inside (label i) x →
      (hasLeft (grp i)=true → source i<x) ∧ (hasLeft (grp i)=false → x<source i))
    (sealed:∀i∈sites,∀j∈sites,donor i<receipt j → receipt j<receipt i →
      ¬(min (source i) (rank i)<rank j ∧ rank j<max (source i) (rank i))) :
    NoGroupedAlternation sites grp rank label := by
  intro a am b bm c cm d dm ag cg dg ab bc cd ac bd
  by_contra ne
  have bU:=convex a am b bm c cm ac ab bc
  have cV:=convex b bm c cm d dm bd bc cd
  have fa:=face a am _ bU
  have fb:=face b bm _ cV
  have fc:=face c cm _ (ac ▸ bU)
  have fd:=face d dm _ (bd ▸ cV)
  rw [ag] at fa
  rw [cg] at fc
  rw [dg] at fd
  have A:=snap a am
  have B:=snap b bm
  have C:=snap c cm
  have D:=snap d dm
  rw [ag] at A
  rw [cg] at C
  rw [dg] at D
  have la:=life a am
  have lb:=life b bm
  have lc:=life c cm
  have ld:=life d dm
  rw [← ac] at lc
  rw [← bd] at ld
  rcases nested a am b bm ne bU with first|second
  · have cb:=lc.2.trans_le (first.trans lb.1)
    have c_d:=lc.2.trans_le (first.trans ld.1)
    cases h:hasLeft (grp b) with
    | true =>
      have dir:=fd.1 h
      exact sealed d dm c cm (D.1.trans_le C.2) c_d ⟨by omega,by omega⟩
    | false =>
      have dir:=fb.2 h
      exact sealed b bm c cm (B.1.trans_le C.2) cb ⟨by omega,by omega⟩
  · have ba:=lb.2.trans_le (second.trans la.1)
    have b_c:=lb.2.trans_le (second.trans lc.1)
    cases h:hasLeft (grp b) with
    | true =>
      have dir:=fc.1 h
      exact sealed c cm b bm (C.1.trans_le B.2) b_c ⟨by omega,by omega⟩
    | false =>
      have dir:=fa.2 h
      exact sealed a am b bm (A.1.trans_le B.2) ba ⟨by omega,by omega⟩
end
end SplayLossRuns
#print axioms SplayLossRuns.no_grouped_crossing
