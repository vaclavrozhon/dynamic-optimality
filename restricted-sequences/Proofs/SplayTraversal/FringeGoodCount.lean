import SplayTraversal.FringeGood

namespace SplayTraversal.Fringe
open BinaryTree SplayTree SplayTraversal.Physical

/-- A timestamp of a previous genuine winner can be reused for its name
until the next true hit, by fresh_cover and preserve_cover. -/
def Marked {m : Nat} (T : BinaryTree Nat) (w : Fin m→Nat) (i : Fin m) (lo hi y : Nat) : Prop :=
  ∃u : Fin m,u < i ∧ (w u<lo ∨ hi<w u) ∧ Nonempty (Covered (splaySeq T w i.castSucc) y (w u))

/-- At most one already marked interval key can use a previously unqueried
opposite partner on one physical exterior row. -/
theorem one_fresh_opposite {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (av : Avoid231 w) (distinct : Function.Injective w)
    (i : Fin m) (out : w i<lo ∨ hi<w i) (E : Finset Nat)
    (inc : ∀y∈E,lo≤y ∧ y≤hi)
    (fresh : ∀y∈E,∃dy : Fin m,i < dy ∧ w dy=y)
    (marked : ∀y∈E,Marked T w i lo hi y)
    (seen : ∀y∈E,y∈visited (splaySeq T w i.castSucc) (w i))
    (paired : ∀y∈E,∃q : Fin m,i < q ∧ between (w q) y (w i) ∧
      w q∈visited (splaySeq T w i.castSucc) (w i) ∧
      Adjacent y (w q) (visited (splaySeq T w i.castSucc) (w i))) : E.card≤1 := by
  classical
  let U (y : Nat) := ∃u : Fin m,u < i ∧ hi<w u ∧ Nonempty (Covered (splaySeq T w i.castSucc) y (w u))
  have below {y} (mem : y∈E) (no : ¬U y) : ∃u : Fin m,u < i ∧ w u<lo ∧ Nonempty (Covered (splaySeq T w i.castSucc) y (w u)) := by
    obtain ⟨u,ui,dir,crt⟩:=marked _ mem
    exact ⟨u,ui,dir.resolve_right (fun high=>no ⟨u,ui,high,crt⟩),crt⟩
  have noPair : ∀a∈E,∀b∈E,a<b→False := by
    intro a ma b mb ab
    have ra:=inc a ma
    have rb:=inc b mb
    have ord:=seq_bst bst w i.castSucc
    rcases out with xl|xr
    · by_cases yes:U a
      · obtain ⟨u,_,hi',⟨c⟩⟩:=yes
        exact away_left ord c (by omega) ab (by omega) (seen _ ma) (seen _ mb)
      · obtain ⟨u,ui,base,⟨c⟩⟩:=below ma yes
        obtain ⟨q,iq,opp,qH,adj⟩:=paired _ mb
        unfold between at opp
        exact facing_left w bst has av distinct ui iq c (by omega) (by omega) (by omega) ab
          (seen _ ma) (seen _ mb) qH adj
    · by_cases yes:U b
      · obtain ⟨db,ib,wb⟩:=fresh _ mb
        obtain ⟨u,ui,base,⟨c⟩⟩:=yes
        obtain ⟨q,iq,opp,qH,adj⟩:=paired _ ma
        unfold between at opp
        subst b
        exact facing_right w bst has av distinct ui ib iq c (by omega) ab (by omega) (by omega)
          (seen _ ma) (seen _ mb) qH adj
      · obtain ⟨u,_,low,⟨c⟩⟩:=below mb yes
        exact away_right ord c (by omega) ab (by omega) (seen _ ma) (seen _ mb)
  apply Finset.card_le_one.mpr
  intro a ma b mb
  rcases lt_trichotomy a b with lt|eq|gt
  · exact False.elim (noPair _ ma _ mb lt)
  · exact eq
  · exact False.elim (noPair _ mb _ ma gt)

#print axioms one_fresh_opposite
end SplayTraversal.Fringe
