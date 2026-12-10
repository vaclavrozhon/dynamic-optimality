import Geometry.MixedDFSPartialState

/-! Algebra of the protected first-daughter call followed by the remaining
daughter. The two padding equalities are supplied by the literal search. -/
namespace DequeSplit.Fringe.Cut
open DequeBlocks DequePathSearch DequeSplit.Mixed
noncomputable section
set_option maxHeartbeats 900000

def PartialCharge (P M R : List Int) (t : Int) (T : Cut) : Prop :=
  let w:=mixedWord T P.length
  let full:=P++M++R
  let localFee:=T.mixedWork t M
  searchCost t full w+potential (advance t full w) ≤
      localFee+potential P+potential R+4*T.high.size+2*T.fine.size

private theorem below_parts {t : Int} {A B : List Int} (h : Below t (A++B)) :
    Below t A ∧ Below t B :=
  ⟨fun x m=>h x (List.mem_append_left _ m),fun x m=>h x (List.mem_append_right _ m)⟩

/-- A left-first pair of child calls with an explicitly protected suffix. -/
theorem partial_left_calls (l r:Cut) (t:Int) (P L D R:List Int) (g:Int)
    (ln:L.length=l.fine.size)
    (old:Below t ((P++L++[g])++(D++R)))
    (left:PartialCharge P L [g] t l)
    (right:∀Z:List Int, Below (t+l.high.size) (Z++D++R) → PartialCharge Z D R (t+l.high.size) r)
    (pad:advance t ((P++L++[g])++(D++R)) (mixedWord l P.length)=
       advance t (P++L++[g]) (mixedWord l P.length)++(D++R) ∧
      searchCost t ((P++L++[g])++(D++R)) (mixedWord l P.length)=
       searchCost t (P++L++[g]) (mixedWord l P.length)) :
    let full:=(P++L++[g])++(D++R)
    let w:=mixedWord l P.length++mixedWord r (P.length+l.fine.size+1)
    let target:=l.mixedWork t L+r.mixedWork (t+l.high.size) D
    searchCost t full w+potential (advance t full w) ≤
        target+potential P+potential R+2+4*(l.high.size+r.high.size)+2*(l.fine.size+r.fine.size) := by
  let Z:=advance t (P++L++[g]) (mixedWord l P.length)
  have zi:=advance_info t (P++L++[g]) (mixedWord l P.length) ((below_parts old).1)
  have zlen:Z.length=P.length+l.fine.size+1:=by simpa [Z,ln,Nat.add_assoc] using zi.1
  have warm:= (advance_info t _ (mixedWord l P.length) old).2
  rw [pad.1,mixedWord_length] at warm
  have next:=right Z (by simpa only [List.append_assoc,Z] using warm)
  dsimp only [PartialCharge] at left next
  rw [zlen] at next
  dsimp only
  rw [advance_append,price_append,pad.1,pad.2,mixedWord_length]
  have two:=potential_le [g]
  simp only [List.length_singleton,Nat.mul_one] at two
  simp only [Z,List.append_assoc] at left next ⊢
  omega

/-- A right-first pair of child calls with an explicitly protected prefix. -/
theorem partial_right_calls (l r:Cut) (t:Int) (P L D R:List Int) (g:Int)
    (_ln:L.length=l.fine.size)
    (old:Below t ((P++L)++([g]++D++R)))
    (right:PartialCharge [g] D R t r)
    (left:∀Z:List Int, Below (t+r.high.size) (P++L++Z) → PartialCharge P L Z (t+r.high.size) l)
    (pad:advance t ((P++L)++([g]++D++R)) (mixedWord r (P.length+l.fine.size+1))=
       (P++L)++advance t ([g]++D++R) (mixedWord r 1) ∧
      searchCost t ((P++L)++([g]++D++R)) (mixedWord r (P.length+l.fine.size+1))=
       searchCost t ([g]++D++R) (mixedWord r 1)) :
    let full:=(P++L)++([g]++D++R)
    let w:=mixedWord r (P.length+l.fine.size+1)++mixedWord l P.length
    let target:=l.mixedWork (t+r.high.size) L+r.mixedWork t D
    searchCost t full w+potential (advance t full w) ≤
        target+potential P+potential R+2+4*(l.high.size+r.high.size)+2*(l.fine.size+r.fine.size) := by
  let Z:=advance t ([g]++D++R) (mixedWord r 1)
  have warm:=(advance_info t _ (mixedWord r (P.length+l.fine.size+1)) old).2
  rw [pad.1,mixedWord_length] at warm
  have next:=left Z warm
  dsimp only [PartialCharge,List.length_singleton] at right next
  dsimp only
  rw [advance_append,price_append,pad.1,pad.2,mixedWord_length]
  have two:=potential_le [g]
  simp only [List.length_singleton,Nat.mul_one] at two
  simp only [Z,List.append_assoc] at right next ⊢
  omega

end
end DequeSplit.Fringe.Cut
