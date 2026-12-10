module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! A finite laminar family of nonempty integer intervals has at most
2g−1 members on g leaves. Each nonsingleton is charged to an internal
gap that is crossed by no proper member below it. -/
@[expose] public section
namespace SplayLaminar
open Finset
structure Band where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

namespace Band
def Has (I : Band) (x : Nat) : Prop := I.lo≤x ∧ x<I.hi
def Within (I J : Band) : Prop := J.lo≤I.lo ∧ I.hi≤J.hi
def Joins (I J : Band) : Prop := I.lo<J.hi ∧ J.lo<I.hi
def Across (I : Band) (t : Nat) : Prop := I.lo<t ∧ t<I.hi
def Valid (g : Nat) (I : Band) : Prop := I.lo<I.hi ∧ I.hi≤g

instance (I : Band) (x : Nat) : Decidable (I.Has x) := by unfold Has; infer_instance
instance (I J : Band) : Decidable (I.Within J) := by unfold Within; infer_instance

theorem within_trans {A B C : Band} (ab : A.Within B) (bc : B.Within C) : A.Within C :=
  ⟨bc.1.trans ab.1,ab.2.trans bc.2⟩

theorem within_antisymm {A B : Band} (ab : A.Within B) (ba : B.Within A) : A=B := by
  cases A; cases B; simp only [Within] at ab ba; congr 1 <;> omega

theorem has_of_within {I J : Band} {x : Nat} (a : I.Has x) (ij : I.Within J) : J.Has x :=
  ⟨ij.1.trans a.1,a.2.trans_le ij.2⟩

theorem joins_of_same {I J : Band} {x : Nat} (a : I.Has x) (b : J.Has x) : I.Joins J :=
  ⟨a.1.trans_lt b.2,b.1.trans_lt a.2⟩

end Band

def Laminar (A : Finset Band) : Prop :=
  ∀I∈A,∀J∈A,I.Joins J → I.Within J ∨ J.Within I

def starts (A : Finset Band) (I : Band) : Finset Band :=
  A.filter (fun J => J.lo=I.lo ∧ J.hi<I.hi)

def gap (A : Finset Band) (I : Band) : Nat :=
  max (I.lo+1) ((starts A I).sup Band.hi)

theorem gap_inside {A : Finset Band} {I : Band} (big : I.lo+1<I.hi) : I.Across (gap A I) := by
  refine ⟨(Nat.lt_succ_self _).trans_le (le_max_left _ _),max_lt big ?_⟩
  apply (Finset.sup_lt_iff ?_).2
  · intro J mem
    exact ((Finset.mem_filter.1 mem).2).2
  · change 0<I.hi
    omega

theorem gap_free {A : Finset Band} (lam : Laminar A) {I J : Band}
    (jm : J∈A) (ji : J.Within I) (ne : J≠I) : ¬J.Across (gap A I) := by
  intro split
  have proper (K : Band) (start : K.lo=I.lo) (endp : K.hi<I.hi) (km : K∈A) :
      K.hi≤gap A I :=
    (Finset.le_sup (s:=starts A I) (f:=Band.hi) ((Finset.mem_filter.2 ⟨km,start,endp⟩))).trans
      (le_max_right _ _)
  have fin (e : J.lo=I.lo) : J.hi<I.hi := by
    have n := ji.2
    by_contra! h
    apply ne
    exact Band.within_antisymm ji ⟨e.le,h⟩
  have distinct : J.lo≠I.lo := by
    intro e
    exact (Nat.not_lt_of_ge (proper J e (fin e) jm)) split.2
  have greater : I.lo<J.lo := lt_of_le_of_ne ji.1 (Ne.symm distinct)
  have inside : I.lo+1<(starts A I).sup Band.hi := by
    have low := split.1
    change J.lo < max (I.lo+1) ((starts A I).sup Band.hi) at low
    omega
  obtain ⟨K,km,hk⟩ := Finset.exists_mem_eq_sup (s:=starts A I) (f:=Band.hi) (by
    by_contra! empty
    simp [empty] at inside)
  obtain ⟨ka,kl,kh⟩ := Finset.mem_filter.1 km
  have kg : gap A I=K.hi := by
    unfold gap
    rw [max_eq_right inside.le,hk]
  have cross := split
  rw [kg] at cross
  have kj : K.Joins J := ⟨kl.le.trans ji.1 |>.trans_lt (cross.1.trans cross.2),cross.1⟩
  rcases lam K ka J jm kj with small|large
  · have not := small.1
    omega
  · exact (Nat.not_lt_of_ge large.2) cross.2

theorem gap_injOn {A : Finset Band} (lam : Laminar A) {I J : Band}
    (im : I∈A) (jm : J∈A) (ib : I.lo+1<I.hi) (jb : J.lo+1<J.hi)
    (eq : gap A I=gap A J) : I=J := by
  by_contra n
  have a := gap_inside (A:=A) ib
  have b := gap_inside (A:=A) jb
  rw [←eq] at b
  have overlap : I.Joins J := ⟨a.1.trans b.2,b.1.trans a.2⟩
  rcases lam I im J jm overlap with ij|ji
  · exact gap_free lam im ij n (eq ▸ a)
  · exact gap_free lam jm ji (Ne.symm n) b

theorem laminar_card (A : Finset Band) (g : Nat)
    (v : ∀I∈A,I.Valid g) (lam : Laminar A) : A.card ≤ g+(g-1) := by
  let singles := A.filter (fun I=>I.hi=I.lo+1)
  let nons := A.filter (fun I=>I.hi≠I.lo+1)
  have s : singles.card ≤ g := by
    calc
      _ ≤ (Finset.range g).card := Finset.card_le_card_of_injOn Band.lo
        (fun I hi=>Finset.mem_range.2 ((v I (Finset.mem_filter.1 hi).1).1.trans_le
          (v I (Finset.mem_filter.1 hi).1).2)) (by
          intro I im J jm eq
          obtain ⟨_,ic⟩ := Finset.mem_filter.1 im
          obtain ⟨_,jc⟩ := Finset.mem_filter.1 jm
          change I.lo=J.lo at eq
          cases I;cases J;simp_all)
      _ = _ := Finset.card_range _
  have n : nons.card ≤ g-1 := by
    have big {I} (m : I∈nons) : I.lo+1<I.hi := by
      obtain ⟨ia,neq⟩ := Finset.mem_filter.1 m
      have p := (v I ia).1
      omega
    calc
      _ ≤ (Finset.range (g-1)).card := Finset.card_le_card_of_injOn (fun I=>gap A I-1)
        (fun I im=>by
          have h := gap_inside (A:=A) (big im)
          have e := (v I (Finset.mem_filter.1 im).1).2
          apply Finset.mem_range.2
          obtain ⟨l,r⟩ := h
          change gap A I - 1 < g - 1
          omega) (by
          intro I im J jm eq
          have l := (gap_inside (A:=A) (big im)).1
          have r := (gap_inside (A:=A) (big jm)).1
          apply gap_injOn lam (Finset.mem_filter.1 im).1 (Finset.mem_filter.1 jm).1 (big im) (big jm)
          change gap A I-1=gap A J-1 at eq
          omega)
      _ = _ := Finset.card_range _
  have total : singles.card+nons.card=A.card := Finset.card_filter_add_card_filter_not _
  omega

#print axioms laminar_card
end SplayLaminar
