import Splay.CohortExitLocal

/-! A finite set of unaccounted first exits from a real physical release
uses only three entries per actual multikey round and a terminal allowance.
Protection against repeated theft is valid even when no intervening
operation serves the block, including arbitrarily many park/unpark cycles. -/
namespace DequeSplay.Cohort
open CohortBudget
namespace Follow
variable {H : Trace} {s : Nat} {seed : List Nat}

def Multi (F : Follow H s seed) (t : Nat) := s≤t ∧ t<H.n ∧
    2≤(F.members t).length ∧ Active H t (F.members t)

def BadExit (F : Follow H s seed) (t y : Nat) : Prop :=
  s≤t ∧ t<H.n ∧ y∈F.members t ∧ y∉F.members (t+1) ∧ ¬Internal H t (F.members t) y

def beforeRank (D : Finset Nat) (t : Nat) := (D.filter (·<t)).card

private theorem beforeRank_lt {D : Finset Nat} {i j u : Nat}
    (inside : u∈D) (lo : i≤u) (hi : u<j) : beforeRank D i < beforeRank D j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_of_subset (by
    intro x h; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,by have := (Finset.mem_filter.mp h).2; omega⟩) |>.mpr
  exact ⟨u,Finset.mem_filter.mpr ⟨inside,hi⟩,fun h=>by have := (Finset.mem_filter.mp h).2; omega⟩

private theorem singleton_same {xs : List Nat} (l : xs.length<2) {x y : Nat}
    (a : x∈xs) (b : y∈xs) : x=y := by
  cases xs with
  | nil => simp at a
  | cons z zs =>
    have len : zs.length=0 := by simpa using l
    have e := List.length_eq_zero_iff.mp len; subst zs
    simp at a b; exact a.trans b.symm

noncomputable def ticket (F : Follow H s seed) (D : Finset Nat) (t y : Nat) : Nat := by
  classical
  exact if (F.members t).length<2 then 3*D.card+1 else
    3*beforeRank D t + (if H.op t=.shift y then 0 else if Least (F.members t) y then 1 else 2)

/-- The date set need only describe true multikey rounds up to an optional
horizon. Prefix accounting and terminal accounting use the same injection. -/
theorem ticket_injective (F : Follow H s seed) (D : Finset Nat) (horizon : Nat)
    (complete : ∀u, u<horizon → (u∈D ↔ Multi F u))
    {i j x y} (early : i<horizon) (late : j<horizon)
    (a : F.BadExit i x) (b : F.BadExit j y) (same : F.ticket D i x=F.ticket D j y) : x=y := by
  classical
  obtain ⟨si,iv,xi,xg,xb⟩ := a
  obtain ⟨sj,jv,yj,yg,yb⟩ := b
  have rk {t} : beforeRank D t≤D.card := Finset.card_le_card (Finset.filter_subset ..)
  have rankSm {t} (inD : t∈D) : beforeRank D t<D.card := by
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset ..)).mpr
      ⟨t,inD,by simp⟩
  have smallVsBig {u v l m} (small : (F.members u).length<2) (big : ¬(F.members v).length<2)
      (bound : v<horizon) (w : F.BadExit v m) : F.ticket D u l ≠ F.ticket D v m := by
    obtain ⟨sv,vv,vm,loss,norm⟩ := w
    simp only [ticket,small,big,ite_true,ite_false]
    split_ifs with hit left
    · have := rk (t:=v); omega
    all_goals
      have hg := (F.loss_cases sv vv vm loss).resolve_left hit
      have inD : v∈D := (complete v bound).2 ⟨sv,vv,by omega,hg.1⟩
      have := rankSm inD
      omega
  by_cases ss : (F.members i).length<2
  · by_cases st : (F.members j).length<2
    · rcases le_total i j with ij|ji
      · exact singleton_same ss xi ((F.shrinks si ij (by omega)).subset yj)
      · exact singleton_same st ((F.shrinks sj ji (by omega)).subset xi) yj
    · exact False.elim <| smallVsBig ss st late ⟨sj,jv,yj,yg,yb⟩ same
  by_cases st : (F.members j).length<2
  · exact False.elim <| smallVsBig st ss early ⟨si,iv,xi,xg,xb⟩ same.symm
  simp only [ticket,ss,st,ite_false] at same
  have acts (t z : Nat) (st : s≤t) (tv : t<H.n) (m : z∈F.members t)
      (gone : z∉F.members (t+1)) (bad : ¬Internal H t (F.members t) z)
      (notCut : H.op t≠.shift z) :
      Active H t (F.members t) ∧ (Least (F.members t) z ∨ Greatest (F.members t) z) := by
    obtain ⟨act,head|last|good⟩ := (F.loss_cases st tv m gone).resolve_left notCut
    · exact ⟨act,.inl head⟩
    · exact ⟨act,.inr last⟩
    · exact False.elim (bad good)
  have hitDate {u v} (hu : u∈D) (hv : v∈D) (matchRank : beforeRank D u=beforeRank D v) : u=v := by
    rcases lt_trichotomy u v with uv|eq|vu
    · have := beforeRank_lt hu le_rfl uv; omega
    · exact eq
    · have := beforeRank_lt hv le_rfl vu; omega
  have theftOrder {u v a b} (lo : s≤u) (uv : u<v) (vH : v<H.n) (vE : v<horizon)
      (uOp : H.op u=.shift a) (vOp : H.op v=.shift b) (ua : a∈F.members u)
      (vb : b∈F.members v) (vSize : 2≤(F.members v).length) : beforeRank D u<beforeRank D v := by
    obtain ⟨q,uq,qv,act⟩ := two_promotions_need_round F lo uv vH uOp vOp ua vb
    have shr := (F.shrinks (by omega : s≤q) (by omega : q≤v) (by omega)).length_le
    have mark := (complete q (by omega)).2 ⟨by omega,by omega,by omega,act⟩
    exact beforeRank_lt mark (by omega) qv
  by_cases cutI : H.op i=.shift x
  · by_cases cutJ : H.op j=.shift y
    · simp only [cutI,cutJ,ite_true,Nat.add_zero] at same
      rcases lt_trichotomy i j with ij|eq|ji
      · have := theftOrder si ij jv late cutI cutJ xi yj (by omega); omega
      · subst j; exact Op.shift.inj (cutI.symm.trans cutJ)
      · have := theftOrder sj ji iv early cutJ cutI yj xi (by omega); omega
    · simp only [cutI,cutJ,ite_true,ite_false,Nat.add_zero] at same; split at same <;> omega
  by_cases cutJ : H.op j=.shift y
  · simp only [cutI,cutJ,ite_true,ite_false,Nat.add_zero] at same; split at same <;> omega
  obtain ⟨actI,ei⟩ := acts i x si iv xi xg xb cutI
  obtain ⟨actJ,ej⟩ := acts j y sj jv yj yg yb cutJ
  have di := (complete i early).2 ⟨si,iv,by omega,actI⟩
  have dj := (complete j late).2 ⟨sj,jv,by omega,actJ⟩
  simp only [cutI,cutJ,ite_false] at same
  by_cases hi : Least (F.members i) x <;> by_cases hj : Least (F.members j) y <;>
    simp only [hi,hj,ite_true,ite_false] at same
  · have := hitDate di dj (by omega); subst j; exact least_unique hi hj
  · omega
  · omega
  · have := hitDate di dj (by omega); subst j
    exact greatest_unique (ei.resolve_left hi) (ej.resolve_left hj)

theorem ticket_lt (F : Follow H s seed) (D : Finset Nat) (t y : Nat) :
    F.ticket D t y < 3*(1+D.card) := by
  classical
  have b : beforeRank D t≤D.card := Finset.card_le_card (Finset.filter_subset ..)
  simp only [ticket]; split_ifs <;> omega

end Follow
end DequeSplay.Cohort
