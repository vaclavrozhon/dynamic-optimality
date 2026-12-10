import SplayTraversal.FringeMatch
import Mathlib.Data.Nat.Log

/-! Integer credits for matched contour blocks. The estimates hold with any
prefix alignment of the physical two-frame partition. -/
namespace SplayTraversal.Fringe
open DequeSplay.RightCompiler

inductive Role where | single | lose | win
  deriving DecidableEq

def tape : Matching → List (Nat × Role)
  | .done _=>[]
  | .single k _ m=>(k,.single)::tape m
  | .pair k _ z _ m=>(k,.lose)::(z,.win)::tape m

def winCount (w : List (Nat×Role)) := w.countP fun a=>a.2==.win
def lossCount (w : List (Nat×Role)) := w.countP fun a=>a.2==.lose
def singleCount (w : List (Nat×Role)) := w.countP fun a=>a.2==.single

theorem tape_keys (m : Matching) : (tape m).map Prod.fst=contacts m := by
  induction m <;> simp_all [tape,contacts]

theorem tape_kept (m : Matching) :
    ((tape m).filter (fun a=>a.2!=.lose)).map Prod.fst=winners m := by
  induction m <;> simp_all [tape,winners]

theorem tally (w : List (Nat×Role)) :
    winCount w+lossCount w+singleCount w=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨k,r⟩
    cases r <;> simp [winCount,lossCount,singleCount,BEq.beq] at * <;> omega

theorem take_balanced (m : Matching) (d : Nat) :
    winCount ((tape m).take d)≤lossCount ((tape m).take d) ∧
    lossCount ((tape m).take d)≤winCount ((tape m).take d)+1 := by
  induction m generalizing d with
  | done t=>simp [tape,winCount,lossCount]
  | single a A m ih=>
    cases d with
    | zero=>simp [winCount,lossCount]
    | succ d=>simpa [tape,winCount,lossCount,List.countP_cons,BEq.beq,decide] using ih d
  | pair a A b B m ih=>
    cases d with
    | zero=>simp [winCount,lossCount]
    | succ d=>
      cases d with
      | zero=>simp [tape,winCount,lossCount,BEq.beq]
      | succ d=>
        have h:=ih d
        simp [tape,winCount,lossCount,BEq.beq] at h ⊢
        omega

theorem subword_balance (m : Matching) (p w s : List (Nat×Role)) (decomp : tape m=p++w++s) :
    winCount w≤lossCount w+1 ∧ lossCount w≤winCount w+1 := by
  have left:=take_balanced m p.length
  have right:=take_balanced m (p++w).length
  rw [decomp,List.append_assoc] at left
  rw [decomp] at right
  simp only [List.take_left] at left right
  simp only [winCount,lossCount,List.countP_append] at left right ⊢
  omega

/-- The extra bottom credit pays for the last occurrence of a label. -/
def credit (m : Nat) : Nat := if m=0 then 0 else 1+Nat.clog 2 m

theorem credit_mono {a b : Nat} (le : a≤b) : credit a≤credit b := by
  by_cases z : a=0
  · simp [credit,z]
  · have b0 : b≠0 := by omega
    simpa [credit,z,b0] using Nat.clog_mono_right 2 le

theorem half_releases {a k : Nat} (large : 2≤k) (survive : a≤(k+1)/2) :
    credit a+1≤credit k := by
  have pos : 0<(k+1)/2 := by omega
  have mono:=credit_mono survive
  have log:=Nat.clog_of_two_le (b:=2) (by decide) large
  have eql : k+2-1=k+1 := by omega
  rw [eql] at log
  simp only [credit,pos.ne',show k≠0 by omega,↓reduceIte] at mono ⊢
  omega

/-- A complete contour block with no unmatched positions pays a full unit
even when one physical pair crosses each end of the block. -/
theorem complete_block_releases (m : Matching) (p w s : List (Nat×Role))
    (decomp : tape m=p++w++s) (matched : singleCount w=0) (large : 2≤w.length) :
    credit (winCount w)+1≤credit w.length := by
  have h:=subword_balance m p w s decomp
  have n:=tally w
  exact half_releases large (by omega)



abbrev Slice := List (Nat×Role)

def stalled (w : Slice) := decide (w.length=1 ∧ winCount w=1)

theorem no_adjacent_stall (m : Matching) (p a b s : Slice)
    (decomp : tape m=p++a++b++s) (h : stalled a=true) : stalled b=false := by
  by_contra hb
  have ha : a.length=1 ∧ winCount a=1 := of_decide_eq_true h
  have hb : b.length=1 ∧ winCount b=1 := by simpa [stalled] using hb
  have ba:=tally a
  have bb:=tally b
  have both:=subword_balance m p (a++b) s (by simpa [List.append_assoc] using decomp)
  simp only [winCount,lossCount,List.countP_append] at *
  omega

theorem blocks_bound (m : Matching) (ws : List Slice) (p s : Slice)
    (decomp : tape m=p++ws.flatten++s) :
    ws.length≤2*(ws.countP fun w=>!(stalled w))+1 := by
  induction ws using List.twoStepInduction generalizing p with
  | nil => simp
  | singleton w=>simp
  | cons_cons a b ws ih =>
    have tail:=ih (p++a++b) (by simpa [List.append_assoc] using decomp)
    have hd : tape m=p++a++b++(ws.flatten++s) := by simpa [List.append_assoc] using decomp
    cases aa:stalled a with
    | false =>
      cases bb:stalled b <;> simp [aa,bb] <;> omega
    | true =>
      have bb:=no_adjacent_stall m p a b _ hd aa
      simp [aa,bb]; omega

theorem nonstalled_releases (m : Matching) (p w s : Slice) (decomp : tape m=p++w++s)
    (paid : stalled w=false) (nonempty : w≠[]) (matched : singleCount w=0) :
    credit (winCount w)+1≤credit w.length := by
  by_cases large : 2≤w.length
  · exact complete_block_releases m p w s decomp matched large
  · have leng : w.length=1 := by
      have pos:=List.length_pos_iff.mpr nonempty
      omega
    have winner : winCount w≠1 := by simpa [stalled,leng] using paid
    have t:=tally w
    have z : winCount w=0 := by omega
    simp [credit,z,leng]

#print axioms complete_block_releases
#print axioms blocks_bound
#print axioms nonstalled_releases
end SplayTraversal.Fringe
