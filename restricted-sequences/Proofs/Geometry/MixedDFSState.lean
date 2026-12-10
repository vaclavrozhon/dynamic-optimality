import Geometry.PreorderRow
import Mathlib.Tactic

/-! Ordered-height, rank and timestamp facts for depth-first traversal with
a caller-selected first child at every fork. -/
namespace DequeSplit.Mixed
open DequeHeights DequePathSearch DequeBlocks DequeEquiv
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem filtered_range {N : Nat} (p q : Nat → Bool)
    (incl : ∀i, i<N → p i=true → q i=true) :
    ((List.range N).filter p).length ≤ ((List.range N).filter q).length := by
  apply (List.nodup_range.filter p).length_le_of_subset
  intro i h
  obtain ⟨m,pm⟩:=List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨m,incl i (List.mem_range.mp m) pm⟩

private theorem left_join (L R : List Int) : leftSize (L++R) ≤ leftSize L+leftSize R := by
  let record (s:List Int) (i:Nat) : Bool := decide (NearRecord (atHeight s) i)
  change ((List.range (L++R).length).filter (record (L++R))).length ≤
    ((List.range L.length).filter (record L)).length+((List.range R.length).filter (record R)).length
  rw [List.length_append,List.range_add,List.filter_append,List.filter_map,List.length_append,List.length_map]
  apply Nat.add_le_add
  · apply filtered_range
    intro i hi rec
    have old : NearRecord (atHeight (L++R)) i := of_decide_eq_true rec
    apply decide_eq_true
    intro j ji
    have h:=old j ji
    simpa [atHeight,List.getElem?_append_left (by omega : j<L.length),List.getElem?_append_left hi] using h
  · apply filtered_range
    intro i _ rec
    have old : NearRecord (atHeight (L++R)) (L.length+i) := of_decide_eq_true rec
    apply decide_eq_true
    intro j ji
    have h:=old (L.length+j) (by omega)
    simpa [atHeight,List.getElem?_append_right] using h

theorem potential_join (L R : List Int) : potential (L++R) ≤ potential L+potential R := by
  have l:=left_join L R
  have r:=left_join R.reverse L.reverse
  simp only [potential,List.reverse_append];omega

def word : Tree → Nat → List Nat
  | .nil,_ => []
  | .node l _ rightFirst r,b =>
    let a:=word l b
    let z:=word r (b+l.size+1)
    (b+l.size) :: (if rightFirst then z++a else a++z)

@[simp] theorem word_size (T:Tree) (b:Nat) : (word T b).length=T.size := by
  induction T generalizing b with
  | nil => rfl
  | node l s d r ih jh => cases d <;> simp [word,ih,jh,Tree.size] <;> omega

theorem word_member (T:Tree) (b:Nat) {i} (mem : i ∈ word T b) : b ≤ i ∧ i < b+T.size := by
  induction T generalizing b with
  | nil => simp [word] at mem
  | node l s d r ih jh =>
    cases d <;> simp only [word,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.mem_append] at mem
    all_goals simp only [Tree.size]
    · rcases mem with h | h | h
      · omega
      · have := ih _ h;omega
      · have := jh _ h;omega
    · rcases mem with h | h | h
      · omega
      · have := jh _ h;omega
      · have := ih _ h;omega

theorem word_offset (T:Tree) (s b:Nat) : (word T b).map (s+·)=word T (s+b) := by
  induction T generalizing b with
  | nil => rfl
  | node l t d r ih jh =>
    cases d <;> simp [word,ih,jh,Nat.add_assoc]

def timed : Tree → Int → Tree
  | .nil,_ => .nil
  | .node l _ d r,t =>
    .node (timed l (if d then t+1+r.size else t+1)) t d
      (timed r (if d then t+1 else t+1+l.size))

@[simp] theorem timed_size (T:Tree) (t:Int) : (timed T t).size=T.size := by
  induction T generalizing t with
  | nil => rfl
  | node l s d r ih jh => simp [timed,Tree.size,ih,jh]

theorem timed_lower (T:Tree) (t:Int) {q} (m:q∈(timed T t).times) : t≤q := by
  induction T generalizing t with
  | nil => simp [timed,Tree.times] at m
  | node l s d r ih jh =>
    rcases (show q=t ∨ _ ∨ _ from by simpa [timed,Tree.times] using m) with e|e|e
    · omega
    · have h:=ih _ e; split at h <;> omega
    · have h:=jh _ e; split at h <;> omega

theorem timed_ordered (T:Tree) (t:Int) : (timed T t).ordered := by
  induction T generalizing t with
  | nil => trivial
  | node l s d r ih jh =>
    refine ⟨?_,ih _,jh _⟩
    intro v m
    rcases List.mem_append.mp m with h|h
    · have k:=timed_lower l _ h; split at k <;> omega
    · have k:=timed_lower r _ h; split at k <;> omega

theorem timed_fresh (T:Tree) (t:Int) {xs:List Int} (old:Below t xs) : (timed T t).Fresh xs := by
  intro q m x h
  exact (old x h).trans_le (timed_lower T t m)

private theorem input_take (xs : List Int) (i : Nat) (v:Int) (tail : List Int)
    (eq : xs.drop i=v::tail) : xs=xs.take i++v::tail := by rw [←eq,List.take_append_drop]

theorem advance_info (t:Int) (xs:List Int) (w:List Nat) (old:Below t xs) :
    (advance t xs w).length=xs.length ∧ Below (t+w.length) (advance t xs w) := by
  induction w generalizing t xs with
  | nil => simpa [advance] using old
  | cons i w ih =>
    have step : (searchAt t xs i).length=xs.length ∧ Below (t+1) (searchAt t xs i) := by
      cases eq : xs.drop i with
      | nil =>
        simp only [searchAt,eq,true_and]
        exact fun z m => (old z m).trans (by omega)
      | cons v tail =>
        have re:=input_take xs i v tail eq
        have old' : Below t (xs.take i++v::tail) := re ▸ old
        have cold : Below (t+1) (searchRow t (xs.take i) v tail) := by
          intro z hz
          simp only [searchRow,List.mem_append,List.mem_reverse,List.mem_cons] at hz
          rcases hz with l|rfl|r
          · exact scan_below t v (xs.take i).reverse (fun k m=>old' k (List.mem_append_left _ (List.mem_reverse.mp m))) z l
          · omega
          · exact scan_below t v tail (fun k m=>old' k (by simp [m])) z r
        simp only [searchAt,eq]
        refine ⟨?_,cold⟩
        have len:=congrArg List.length re
        simpa [searchRow] using len.symm
    have done:=ih (t+1) _ step.2
    refine ⟨done.1.trans step.1,?_⟩
    have clk:t+(i::w).length=t+1+w.length:=by simp;omega
    simpa only [advance,clk] using done.2

end
end DequeSplit.Mixed
