import SplayTraversal.FringeCredits

/-! A finite-horizon, two-account estimate for a whole matched physical
prefix split into successive positive label blocks. Unvisited suffixes are
explicit. A crossed partialFee block, replenished bad keys, and singles in a
previously all-good label are the only external payments. -/
namespace SplayTraversal.Fringe
open DequeSplay.RightCompiler

theorem credit_succ (n : Nat) : credit (n+1)≤credit n+1 := by
  by_cases nz : n=0
  · simp [credit,nz]
  · have pw:=Nat.le_pow_clog (by decide : 1<2) n
    have ppos : 0<2^(Nat.clog 2 n) := by positivity
    have bound:= (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
      (show n+1 ≤ 2^(Nat.clog 2 n+1) by rw [Nat.pow_succ]; omega)
    simp only [credit,nz,Nat.add_one_ne_zero,↓reduceIte]; omega

theorem credit_increase (a d : Nat) : credit (a+d)≤credit a+d := by
  induction d with
  | zero=>simp
  | succ d ih=>
    have h:=credit_succ (a+d)
    simpa only [Nat.add_assoc] using h.trans (Nat.add_le_add_right ih 1)

structure Account where
  word : Slice
  tail : Nat
  badBefore : Nat
  badAfter : Nat
  replenished : Nat
  positive : word≠[]
  clears : tail=0 → badAfter≤replenished
  growth : badAfter≤badBefore+replenished

namespace Account

def old (a : Account) := credit (a.word.length+a.tail)+credit a.badBefore

def new (a : Account) := credit (winCount a.word+singleCount a.word+a.tail)+credit a.badAfter

def partialFee (a : Account) := if 0<a.tail then 1 else 0

def goodSingles (a : Account) := if a.badBefore=0 then singleCount a.word else 0

def bill (a : Account) := a.partialFee+a.goodSingles+a.replenished

theorem one (m : Matching) (a : Account) (p s : Slice) (hit : tape m=p++a.word++s) :
    (if stalled a.word then 0 else 1)+a.new ≤ a.old+a.bill := by
  have counts:=tally a.word
  have mono:=credit_mono (show winCount a.word+singleCount a.word+a.tail≤a.word.length+a.tail by omega)
  have bad:= (credit_mono a.growth).trans (credit_increase a.badBefore a.replenished)
  by_cases full : a.tail=0
  · have once : credit a.replenished≤a.replenished := by simpa [credit] using credit_increase 0 a.replenished
    have allBad' := (credit_mono (a.clears full)).trans once
    by_cases ready : a.badBefore=0
    · by_cases paired : singleCount a.word=0
      · cases stalledEq : stalled a.word with
        | true =>
          simp only [stalledEq,↓reduceIte,old,new,bill,partialFee,goodSingles,full,ready,
            paired,Nat.lt_irrefl,zero_add,add_zero] at *
          omega
        | false =>
          have inc:=nonstalled_releases m p a.word s hit stalledEq a.positive paired
          simp only [stalledEq,Bool.false_eq_true,↓reduceIte,old,new,bill,partialFee,goodSingles,full,
            ready,paired,Nat.lt_irrefl,zero_add,add_zero] at *
          omega
      · simp only [old,new,bill,partialFee,goodSingles,full,ready,Nat.lt_irrefl,↓reduceIte,zero_add,add_zero] at *
        split <;> omega
    · have initial : 0<credit a.badBefore := by simp [credit,ready]
      simp only [old,new,bill,partialFee,goodSingles,full,ready,Nat.lt_irrefl,↓reduceIte,zero_add,add_zero] at *
      split <;> omega
  · have pos : 0<a.tail := Nat.pos_of_ne_zero full
    simp only [old,new,bill,partialFee,pos,↓reduceIte] at *
    split <;> omega

end Account

private theorem list_budget (m : Matching) (as : List Account) (p s : Slice)
    (decomp : tape m=p++(as.map Account.word).flatten++s) :
    (as.countP fun a=>!(stalled a.word))+(as.map Account.new).sum≤
      (as.map Account.old).sum+(as.map Account.bill).sum := by
  induction as generalizing p with
  | nil=>simp
  | cons a as ih=>
    have head:=a.one m p ((as.map Account.word).flatten++s)
      (by simpa [List.append_assoc] using decomp)
    have tail:=ih (p++a.word) (by simpa [List.append_assoc] using decomp)
    cases eq:stalled a.word <;> simp [eq] at head ⊢ <;> omega

/-- A full prefix estimate with the actual nonuniform numbers of singles,
unvisited tails and bad-status replenishments in each touched run. -/
theorem row_budget (m : Matching) (as : List Account)
    (decomp : tape m=(as.map Account.word).flatten) :
    as.length+2*(as.map Account.new).sum≤
      1+2*(as.map Account.old).sum+2*(as.map Account.bill).sum := by
  have cells:=blocks_bound m (as.map Account.word) [] [] (by simpa using decomp)
  have spend:=list_budget m as [] [] (by simpa using decomp)
  simp only [List.length_map,List.countP_map,Function.comp_def] at cells
  omega

#print axioms row_budget
end SplayTraversal.Fringe
