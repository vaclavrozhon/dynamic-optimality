import Geometry.MixedDFSState
import Geometry.TraversalPrune

/-! In a partial DFS the width is counted in dictionary ranks while the
clock advances only at requested nodes. At a passive leaf it is harmless to
complete the split history with fresh times local to that leaf. -/
namespace DequeSplit.Fringe.Cut
open DequeSplit.Mixed DequeHeights DequePathSearch
noncomputable section

def mixedWord : Cut → Nat → List Nat
  | .empty,_ | .port ..,_ => []
  | .node l _ d r,b =>
    let a:=l.mixedWord b
    let z:=r.mixedWord (b+l.fine.size+1)
    (b+l.fine.size)::(if d then z++a else a++z)

@[simp] theorem mixedWord_length (F:Cut) (b:Nat) : (F.mixedWord b).length=F.high.size := by
  induction F generalizing b with
  | empty | port => rfl
  | node l s d r ih jh => cases d <;> simp [mixedWord,ih,jh,high,Tree.size] <;> omega

theorem mixedWord_member (F:Cut) (b:Nat) {i} (mem : i ∈ F.mixedWord b) : b ≤ i ∧ i < b + F.fine.size := by
  induction F generalizing b with
  | empty | port => simp [mixedWord] at mem
  | node l s d r ih jh =>
    cases d <;> simp only [mixedWord,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.mem_append] at mem
    all_goals simp only [fine,Tree.size]
    · rcases mem with h|h|h
      · omega
      · have :=ih _ h;omega
      · have :=jh _ h;omega
    · rcases mem with h|h|h
      · omega
      · have :=jh _ h;omega
      · have :=ih _ h;omega

theorem mixedWord_offset (F:Cut) (s b:Nat) : (F.mixedWord b).map (s+·)=F.mixedWord (s+b) := by
  induction F generalizing b with
  | empty | port => rfl
  | node l t d r ih jh => cases d <;> simp [mixedWord,ih,jh,Nat.add_assoc]

def mixedTimed : Cut → Int → Tree
  | .empty,_ => .nil
  | .port l s d r,t => timed (.node l s d r) t
  | .node l _ d r,t =>
    .node (l.mixedTimed (if d then t+1+r.high.size else t+1)) t d
      (r.mixedTimed (if d then t+1 else t+1+l.high.size))

@[simp] theorem mixedTimed_size (F:Cut) (t:Int) : (F.mixedTimed t).size=F.fine.size := by
  induction F generalizing t with
  | empty => rfl
  | port => simp only [mixedTimed,timed_size,fine]
  | node l s d r ih jh => simp [mixedTimed,fine,Tree.size,ih,jh]

theorem mixedTimed_lower (F:Cut) (t:Int) {q} (m:q∈(F.mixedTimed t).times) : t≤q := by
  induction F generalizing t with
  | empty => simp [mixedTimed,Tree.times] at m
  | port => exact timed_lower _ _ m
  | node l s d r ih jh =>
    rcases (show q=t ∨ _ ∨ _ from by simpa [mixedTimed,Tree.times] using m) with e|e|e
    · omega
    · have h:=ih _ e;split at h <;> omega
    · have h:=jh _ e;split at h <;> omega

theorem mixedTimed_ordered (F:Cut) (t:Int) : (F.mixedTimed t).ordered := by
  induction F generalizing t with
  | empty => trivial
  | port => exact timed_ordered _ _
  | node l s d r ih jh =>
    refine ⟨?_,ih _,jh _⟩
    intro v m
    rcases List.mem_append.mp m with h|h
    · have k:=mixedTimed_lower l _ h;split at k <;> omega
    · have k:=mixedTimed_lower r _ h;split at k <;> omega

theorem mixedTimed_fresh (F:Cut) (t:Int) {xs:List Int} (old:Below t xs) : (F.mixedTimed t).Fresh xs :=
  fun _ m x h=>(old x h).trans_le (mixedTimed_lower F t m)

/-- Actual cost of the destructive split execution with no rows in a passive gap. -/
def mixedWork : Cut → Int → List Int → Nat
  | .empty,_,_ | .port ..,_,_ => 0
  | .node l _ d r,t,xs =>
    let m:=l.fine.size
    let x:=(xs.drop m).headD 0
    let ls:=(scanFrom t x (xs.take m).reverse).reverse
    let rs:=scanFrom t x (xs.drop (m+1))
    1 + ls.count t + rs.count t +
      l.mixedWork (if d then t+1+r.high.size else t+1) ls +
      r.mixedWork (if d then t+1 else t+1+l.high.size) rs

theorem mixedWork_le (F:Cut) (t:Int) (xs:List Int) :
    F.mixedWork t xs ≤ (F.mixedTimed t).cost xs := by
  induction F generalizing t xs with
  | empty | port => simp only [mixedWork,Nat.zero_le]
  | node l s d r ih jh =>
    simp only [mixedWork,mixedTimed,Tree.cost,mixedTimed_size]
    exact Nat.add_le_add (Nat.add_le_add_left (ih _ _) _) (jh _ _)

theorem mixedWork_split (l r:Cut) (s t:Int) (d:Bool) (L R:List Int) (x:Int)
    (len:L.length=l.fine.size) :
    (node l s d r).mixedWork t (L++x::R) =
      1+(scanBack t x L).count t+(scanFrom t x R).count t +
      l.mixedWork (if d then t+1+r.high.size else t+1) (scanBack t x L) +
      r.mixedWork (if d then t+1 else t+1+l.high.size) (scanFrom t x R) := by
  simp [mixedWork,scanBack,←len]

end
end DequeSplit.Fringe.Cut
