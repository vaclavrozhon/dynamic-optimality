import Geometry.IntervalPhaseEnergy
import Geometry.IntervalPhaseReverse

/-! Literal physical rows while the current block is immediately right of
the served interval. The left waiting shore is stored facing outward. -/
namespace DequeSplit.IntervalPhases
open DequeEquiv DequeHeights DequePathSearch DequeSplit.Mixed
noncomputable section

structure Frame where
  left : Blocks
  past : Blocks
  active : List Int
  right : Blocks

namespace Frame

def prefixSize (F:Frame) := F.left.flatten.length+F.past.flatten.length
def array (F:Frame) := F.left.flatten.reverse++F.past.flatten++F.active++F.right.flatten
def credit (F:Frame) := waiting F.left+served F.past+waiting F.right
def good (F:Frame) : Prop := Proper F.left ∧ Proper F.past ∧ Proper F.right

private theorem up_proper (t b:Int) (cs:Blocks) (p:Proper cs) : Proper (up t b cs) := by
  induction cs generalizing b with
  | nil => exact p
  | cons c cs ih =>
    intro z mem
    rcases List.mem_cons.mp mem with rfl|m
    · intro zero
      have len:=congrArg List.length zero
      have nc:=p c List.mem_cons_self
      simp only [scanFrom_length,List.length_nil] at len
      exact nc (List.length_eq_zero_iff.mp len)
    · exact ih _ (fun d dm=>p _ (by simp [dm])) _ m

private theorem proper_flip (cs:Blocks) (p:Proper cs) : Proper (flip cs) := by
  intro c m
  obtain ⟨d,h,rfl⟩:=List.mem_map.mp m
  simpa using p d (List.mem_reverse.mp h)

private theorem down_proper (t b:Int) (cs:Blocks) (p:Proper cs) : Proper (down t b cs) :=
  proper_flip _ (up_proper _ _ _ (proper_flip _ p))

def next (F:Frame) (t:Int) (L:List Int) (x:Int) (R:List Int) : Frame :=
  let b:=L.reverse.foldl max x
  let h:=R.foldl max x
  ⟨up t (F.past.flatten.reverse.foldl max b) F.left,down t b F.past,
    searchRow t L x R,up t h F.right⟩

theorem next_good (F:Frame) (t:Int) (L:List Int) (x:Int) (R:List Int) (g:F.good) :
    (F.next t L x R).good :=
  ⟨up_proper _ _ _ g.1,down_proper _ _ _ g.2.1,up_proper _ _ _ g.2.2⟩

private theorem up_length (t b:Int) (cs:Blocks) (p:Proper cs) :
    (up t b cs).flatten.length=cs.flatten.length := by rw [flatten_up _ _ _ p,scanFrom_length]

private theorem down_length (t b:Int) (cs:Blocks) (p:Proper cs) :
    (down t b cs).flatten.length=cs.flatten.length := by simp [flatten_down _ _ _ p]

theorem next_prefixSize (F:Frame) (t:Int) (L:List Int) (x:Int) (R:List Int) (g:F.good) :
    (F.next t L x R).prefixSize=F.prefixSize := by
  simp only [prefixSize,next,up_length _ _ _ g.1,down_length _ _ _ g.2.1]

theorem next_row (F:Frame) (t:Int) (L:List Int) (x:Int) (R:List Int)
    (eq:F.active=L++x::R) (g:F.good) :
    searchAt t F.array (F.prefixSize+L.length)=(F.next t L x R).array := by
  let P:=F.left.flatten.reverse++F.past.flatten
  have full:F.array=(P++L)++x::(R++F.right.flatten):=by simp [array,eq,P,List.append_assoc]
  have pos:F.prefixSize+L.length=(P++L).length:=by simp [prefixSize,P,Nat.add_assoc]
  rw [full,pos,searchAt_split]
  simp only [P,searchRow,array,next,flatten_up _ _ _ g.1,flatten_down _ _ _ g.2.1,
    flatten_up _ _ _ g.2.2,List.reverse_append,List.reverse_reverse,scan_append,
    List.append_assoc,List.cons_append]

theorem next_charge (F:Frame) (t:Int) (L:List Int) (x:Int) (R:List Int)
    (_eq:F.active=L++x::R) (g:F.good) (old:Below t F.array) :
    let F':=F.next t L x R
    F'.array.count t+F'.credit ≤ (searchRow t L x R).count t+F.credit+8 := by
  have a:Below t F.left.flatten:=fun z h=>old z (by simp [array,h])
  have d:Below t F.past.flatten:=fun z h=>old z (by simp [array,h])
  have e:Below t F.right.flatten:=fun z h=>old z (by simp [array,h])
  have l:=waiting_up t (F.past.flatten.reverse.foldl max (L.reverse.foldl max x)) F.left g.1 a
  have p:=served_down t (L.reverse.foldl max x) F.past g.2.1 d
  have r:=waiting_up t (R.foldl max x) F.right g.2.2 e
  simp only [array,credit,next,List.count_append,List.count_reverse]
  omega

end Frame
end
end DequeSplit.IntervalPhases
