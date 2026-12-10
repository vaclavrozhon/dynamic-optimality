import Geometry.MixedDFSState

/-! Algebra of the protected first-daughter call followed by the remaining
daughter. The two padding equalities are supplied by the literal search. -/
namespace DequeSplit.Mixed
open DequeBlocks DequePathSearch
noncomputable section
set_option maxHeartbeats 900000

def Bounds (P M R : List Int) (t : Int) (T : Tree) : Prop :=
  let w:=word T P.length
  let full:=P++M++R
  let localFee:=(timed T t).cost M
  localFee ≤ searchCost t full w ∧
    searchCost t full w+potential (advance t full w) ≤
      localFee+potential P+potential R+6*T.size

private theorem below_parts {t : Int} {A B : List Int} (h : Below t (A++B)) :
    Below t A ∧ Below t B :=
  ⟨fun x m=>h x (List.mem_append_left _ m),fun x m=>h x (List.mem_append_right _ m)⟩

/-- A left-first pair of child calls with an explicitly protected suffix. -/
theorem left_calls (l r:Tree) (t:Int) (P L D R:List Int) (g:Int)
    (ln:L.length=l.size)
    (old:Below t ((P++L++[g])++(D++R)))
    (left:Bounds P L [g] t l)
    (right:∀Z:List Int, Below (t+l.size) (Z++D++R) → Bounds Z D R (t+l.size) r)
    (pad:advance t ((P++L++[g])++(D++R)) (word l P.length)=
       advance t (P++L++[g]) (word l P.length)++(D++R) ∧
      searchCost t ((P++L++[g])++(D++R)) (word l P.length)=
       searchCost t (P++L++[g]) (word l P.length)) :
    let full:=(P++L++[g])++(D++R)
    let w:=word l P.length++word r (P.length+l.size+1)
    let target:=(timed l t).cost L+(timed r (t+l.size)).cost D
    target≤searchCost t full w ∧
      searchCost t full w+potential (advance t full w) ≤
        target+potential P+potential R+2+6*(l.size+r.size) := by
  let Z:=advance t (P++L++[g]) (word l P.length)
  have zi:=advance_info t (P++L++[g]) (word l P.length) ((below_parts old).1)
  have zlen:Z.length=P.length+l.size+1:=by simpa [Z,ln,Nat.add_assoc] using zi.1
  have warm:= (advance_info t _ (word l P.length) old).2
  rw [pad.1,word_size] at warm
  have next:=right Z (by simpa only [List.append_assoc,Z] using warm)
  dsimp only [Bounds] at left next
  rw [zlen] at next
  dsimp only
  rw [advance_append,price_append,pad.1,pad.2,word_size]
  change _≤_ ∧ _≤_
  have two:=potential_le [g]
  simp only [List.length_singleton,Nat.mul_one] at two
  simp only [Z,List.append_assoc] at left next ⊢
  constructor <;> omega

/-- A right-first pair of child calls with an explicitly protected prefix. -/
theorem right_calls (l r:Tree) (t:Int) (P L D R:List Int) (g:Int)
    (ln:L.length=l.size)
    (old:Below t ((P++L)++([g]++D++R)))
    (right:Bounds [g] D R t r)
    (left:∀Z:List Int, Below (t+r.size) (P++L++Z) → Bounds P L Z (t+r.size) l)
    (pad:advance t ((P++L)++([g]++D++R)) (word r (P.length+l.size+1))=
       (P++L)++advance t ([g]++D++R) (word r 1) ∧
      searchCost t ((P++L)++([g]++D++R)) (word r (P.length+l.size+1))=
       searchCost t ([g]++D++R) (word r 1)) :
    let full:=(P++L)++([g]++D++R)
    let w:=word r (P.length+l.size+1)++word l P.length
    let target:=(timed l (t+r.size)).cost L+(timed r t).cost D
    target≤searchCost t full w ∧
      searchCost t full w+potential (advance t full w) ≤
        target+potential P+potential R+2+6*(l.size+r.size) := by
  let Z:=advance t ([g]++D++R) (word r 1)
  have warm:=(advance_info t _ (word r (P.length+l.size+1)) old).2
  rw [pad.1,word_size] at warm
  have next:=left Z warm
  dsimp only [Bounds,List.length_singleton] at right next
  dsimp only
  rw [advance_append,price_append,pad.1,pad.2,word_size]
  have two:=potential_le [g]
  simp only [List.length_singleton,Nat.mul_one] at two
  simp only [Z,List.append_assoc] at right next ⊢
  constructor <;> omega

end
end DequeSplit.Mixed
