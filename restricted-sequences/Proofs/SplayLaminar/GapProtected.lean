import SplayLaminar.GapProjectedHistory

/-! Mark both adjacent external gaps of each selected key. Its own
source base survives, and every physical pair losing it survives as a
genuine projected pair, even in the presence of arbitrary unmatched roots. -/
namespace SplayLaminar.GapProjection
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed DequeSplay.RightCompiler

/-- The last entry of the gap word names the extra right-end gap. -/
def Covers (Z S : Finset Nat) (xs : List Nat) : Prop :=
  ∀ (p : List Nat) (a b : Nat) (q : List Nat), xs=p++a::b::q → a∈S → a∈Z ∧ b∈Z

theorem Covers.prefix {Z S : Finset Nat} {u v : List Nat} (h : Covers Z S (u++v)) :
    Covers Z S u := by
  intro p a b q eq mark
  apply h p a b (q++v) _ mark
  rw [eq]
  simp [List.append_assoc]

theorem has_leaf {Z : Finset Nat} {cap y : Nat} {t : Tree}
    (mark : y∈Z) (here : y∈t.inorder++[cap]) : (cut Z cap t).isSome=true := by
  have mem:y∈leaves (cut Z cap t) := by
    rw [leaves_cut]
    exact List.mem_filter.2 ⟨here,decide_eq_true mark⟩
  cases h:cut Z cap t with
  | none => simp [h,leaves] at mem
  | some x => rfl

theorem covers_base {Z S : Finset Nat} {s cap : Nat} {p : List Nat} {t : Tree}
    (h : Covers Z S (p++s::(t.inorder++[cap]))) (m : s∈S) :
    s∈Z ∧ (cut Z cap t).isSome=true := by
  cases e:t.inorder with
  | nil =>
    have hz:=h p s cap [] (by simp [e]) m
    exact ⟨hz.1,has_leaf hz.2 (by simp [e])⟩
  | cons x xs =>
    have hz:=h p s x (xs++[cap]) (by simp [e]) m
    exact ⟨hz.1,has_leaf hz.2 (by simp [e])⟩

theorem eligible_base {Z S : Finset Nat} (m : NearMatch) (cap : Nat)
    (h : Covers Z S (m.before.inorder++[cap])) (s : m.sourceName∈S) :
    m.sourceName∈Z ∧ (nearBase Z cap m).isSome=true := by
  induction m generalizing cap with
  | source x r =>
    apply covers_base (p:=[]) (t:=r) _ s
    simpa [NearMatch.before,NearMatch.sourceName,inorder] using h
  | single a A m ih =>
    apply ih a _ s
    apply Covers.prefix (v:=A.inorder++[cap])
    simpa [NearMatch.before,inorder,List.append_assoc] using h
  | pair b B a A m ih =>
    apply ih a _ s
    apply Covers.prefix (v:=A.inorder++b::(B.inorder++[cap]))
    simpa [NearMatch.before,inorder,List.append_assoc] using h

def trackedLosses (S : Finset Nat) : NearMatch → Nat
  | .source .. => 0
  | .single _ _ m => trackedLosses S m
  | .pair b _ _ _ m => trackedLosses S m + if b∈S then 1 else 0

theorem protected_losses {Z S : Finset Nat} (m : NearMatch) (cap : Nat)
    (h : Covers Z S (m.before.inorder++[cap])) :
    trackedLosses S m ≤ nearPairs Z cap m := by
  induction m generalizing cap with
  | source x r => rfl
  | single a A m ih =>
    apply ih a
    apply Covers.prefix (v:=A.inorder++[cap])
    simpa [NearMatch.before,inorder,List.append_assoc] using h
  | pair b B a A m ih =>
    have hm : Covers Z S (m.before.inorder++[a]) := by
      apply Covers.prefix (v:=A.inorder++b::(B.inorder++[cap]))
      simpa [NearMatch.before,inorder,List.append_assoc] using h
    have low:=ih a hm
    unfold trackedLosses nearPairs
    apply Nat.add_le_add low
    by_cases bm:b∈S
    · have tape : Covers Z S ((m.before.inorder++a::A.inorder)++b::(B.inorder++[cap])) := by
        simpa [NearMatch.before,inorder,List.append_assoc] using h
      obtain ⟨bm',back⟩:=covers_base tape bm
      have front:=has_leaf (t:=A) bm' (List.mem_append_right _ (List.mem_singleton_self b))
      simp [bm,paired,front,back]
    · simp [bm]

private def markNext (S : Finset Nat) : List Nat → Finset Nat
  | a::b::xs => (if a∈S then {a,b} else ∅) ∪ markNext S (b::xs)
  | _ => ∅

theorem markNext_covers (S : Finset Nat) (xs : List Nat) : Covers (markNext S xs) S xs := by
  intro p a b q eq am
  subst xs
  induction p with
  | nil => simp [markNext,am]
  | cons x ps ih =>
    cases ps with
    | nil => exact ⟨Finset.mem_union_right _ ih.1,Finset.mem_union_right _ ih.2⟩
    | cons w ws => exact ⟨Finset.mem_union_right _ ih.1,Finset.mem_union_right _ ih.2⟩

def nextMarks (S : Finset Nat) (xs : List Nat) : Finset Nat := markNext S xs

theorem nextMarks_covers (S : Finset Nat) (xs : List Nat) : Covers (nextMarks S xs) S xs :=
  markNext_covers S xs

private theorem markNext_size (S : Finset Nat) (xs : List Nat) :
    (markNext S xs).card ≤ 2*(xs.filter (fun x=> decide (x∈S))).length := by
  fun_induction markNext S xs with
  | case1 a b xs ih =>
    have union:=Finset.card_union_le (if a∈S then {a,b} else ∅) (markNext S (b::xs))
    by_cases am:a∈S
    · have two:({a,b} : Finset Nat).card ≤ 2 := by
        have := Finset.card_insert_le a ({b} : Finset Nat)
        simpa using this
      rw [ite_eq_left am] at union ⊢
      have num:((a::b::xs).filter (fun x=>decide (x∈S))).length=
          ((b::xs).filter (fun x=>decide (x∈S))).length+1 := by
        rw [List.filter_cons]
        simp only [decide_eq_true am,ite_true,List.length_cons]
      rw [num]
      omega
    · rw [ite_eq_right am] at union
      simpa [am,List.filter_cons] using ih
  | case2 xs hz => cases xs with
    | nil => simp
    | cons x xs => cases xs with
      | nil => simp
      | cons y ys => exact (hz x y ys rfl).elim

theorem nextMarks_size (S : Finset Nat) (xs : List Nat) (clean : xs.Nodup) :
    (nextMarks S xs).card ≤ 2*S.card := by
  apply (markNext_size S xs).trans
  apply Nat.mul_le_mul_left
  have nd: (xs.filter (fun x=>decide (x∈S))).Nodup := clean.filter _
  let l:=xs.filter (fun x=>decide (x∈S))
  have h:l.toFinset⊆S := fun x hx=>of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hx)).2
  have bound:=Finset.card_le_card h
  change (xs.filter (fun x=>decide (x∈S))).toFinset.card≤S.card at bound
  simpa only [List.toFinset_card_of_nodup nd] using bound

#print axioms eligible_base
#print axioms protected_losses
#print axioms nextMarks_size
end SplayLaminar.GapProjection
