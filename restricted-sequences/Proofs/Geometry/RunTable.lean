import Audits.RunTelescope

/-! Build the rectangular run table from its physical adjacencies, a
three-valued run index, and the local return/elbow property. -/
namespace DequeRuns
open DequeGrid

structure Fan where
  n : Nat
  edge : Nat→Nat→Prop
  kind : Nat→Nat→Nat
  small : ∀ {p z},edge p z→kind p z<3
  increasing : ∀ {p z},edge p z→p<z
  elbow : ∀ {p c z e},edge p c→edge p z→edge p e→c<z→z<e→
    kind p c=kind p z→kind p z=kind p e→
    (∀w,edge p w→kind p w=kind p z→c<w→¬w<z)→
    edge c z ∧ ∀b,p<b→b<c→¬edge b z

namespace Fan
variable (F : Fan)

def slotHit (a z : Nat) : Prop := F.edge (a/3) z ∧ a%3=F.kind (a/3) z

attribute [local instance] Classical.propDecidable
noncomputable def row (a : Nat) := (List.range F.n).filter (fun z=>decide (F.slotHit a z))
noncomputable def col (z : Nat) := (List.range (3*F.n)).filter (fun a=>decide (F.slotHit a z))

@[simp] theorem row_mem : z∈F.row a ↔ z<F.n ∧ F.slotHit a z := by simp [row]
@[simp] theorem col_mem : a∈F.col z ↔ a<3*F.n ∧ F.slotHit a z := by simp [col]

theorem rowsOrdered (a : Nat) : (F.row a).Pairwise (·<·) := List.Pairwise.filter _ List.pairwise_lt_range
theorem colsOrdered (z : Nat) : (F.col z).Pairwise (·<·) := List.Pairwise.filter _ List.pairwise_lt_range

theorem match_unique {a b z : Nat} (aa : F.slotHit a z) (bb : F.slotHit b z)
    (eq : a/3=b/3) : a=b := by
  have ea:=aa.2; have eb:=bb.2; rw [eq] at ea; omega

theorem match_span {p z : Nat} (hit : F.edge p z) :
    F.slotHit (3*p+F.kind p z) z := by
  have sm:=F.small hit
  have div : (3*p+F.kind p z)/3=p := by omega
  have rem : (3*p+F.kind p z)%3=F.kind p z := by omega
  exact ⟨by rw [div]; exact hit,by rw [div,rem]⟩

theorem aligned {a z c e : Nat} (_ha : a<3*F.n) (hz : z∈F.row a)
    (prevC : prev (F.row a) z=some c) (nextE : next (F.row a) z=some e) :
    ∃b,next (F.col z) a=some b ∧ b/3=c := by
  obtain ⟨hc,cz⟩:=prev_mem prevC; obtain ⟨he,ze⟩:=next_mem nextE
  obtain ⟨cb,pc,mc⟩:=F.row_mem.mp hc
  obtain ⟨zb,pz,mz⟩:=F.row_mem.mp hz
  obtain ⟨eb,pe,me⟩:=F.row_mem.mp he
  obtain ⟨edge,exclude⟩:=F.elbow pc pz pe cz ze (mc.symm.trans mz) (mz.symm.trans me) (by
    intro w hit eq cw wz
    apply prev_gap (F.rowsOrdered _) prevC _ cw wz
    exact F.row_mem.mpr ⟨Nat.lt_trans wz zb,hit,mz.trans eq.symm⟩)
  let b:=3*c+F.kind c z
  have small:=F.small edge
  have db : b/3=c := by dsimp [b]; omega
  have memB : b∈F.col z := F.col_mem.mpr ⟨by dsimp [b]; omega,F.match_span edge⟩
  have ab : a<b := by have := F.increasing pc; omega
  cases out : next (F.col z) a with
  | none =>
    have n := List.find?_eq_none.mp out b memB
    simp [ab] at n
  | some d =>
    obtain ⟨md,ad⟩:=next_mem out
    have de:=F.col_mem.mp md
    have order : d≤b := by
      have := next_gap (F.colsOrdered _) out memB ab
      omega
    have adiv : a/3<d/3 := by
      by_cases h : a/3<d/3
      · exact h
      · have same : a/3=d/3 := by omega
        exact False.elim ((Nat.ne_of_lt ad) (F.match_unique ⟨pz,mz⟩ de.2 same))
    have ge : c≤d/3 := by
      exact Nat.le_of_not_gt (fun h=>exclude (d/3) adiv h de.2.1)
    exact ⟨d,rfl,by omega⟩

noncomputable def table : Table where
  n:=F.n
  row:=F.row
  col:=F.col
  rowsOrdered:=fun _ _=>F.rowsOrdered _
  colsOrdered:=fun _ _=>F.colsOrdered _
  rowBound:=fun _ _ _ h=>(F.row_mem.mp h).1
  colBound:=fun _ _ _ h=>(F.col_mem.mp h).1
  incidence:=fun _ ha _ hz=>by simp [ha,hz]
  uniqueOwner:=fun _ _ _ ha _ hb eq=>F.match_unique (F.col_mem.mp ha).2 (F.col_mem.mp hb).2 eq
  ordered:=fun _ _ _ h=>F.increasing (F.row_mem.mp h).2.1
  aligned:=fun _ ha _ hz _ _ hc he=>F.aligned ha hz hc he

end Fan
end DequeRuns
