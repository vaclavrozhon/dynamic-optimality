import Geometry.MixedDFSPartialCompose
import Geometry.MixedDFSGuard

/-! The ordinary static dictionary stays present throughout a traversal with
independent child orders. The dormant daughter lies behind the most recent
root. Telescope the two skyline potentials when it becomes active. -/
namespace DequeSplit.Fringe.Cut
open DequeSplit.Mixed DequeHeights DequeBlocks DequePathSearch
noncomputable section

set_option maxHeartbeats 2000000 in
theorem partial_energy (T : Cut) (P M R : List Int) (t : Int)
    (size : M.length=T.fine.size) (old : Below t (P++M++R)) : PartialCharge P M R t T := by
  induction T generalizing P M R t with
  | empty | port =>
    have pa:=potential_join P M
    have both:=potential_join (P++M) R
    have mw:=potential_le M
    simp only [PartialCharge,mixedWord,searchCost,advance,Nat.zero_add]
    omega
  | node l s d r ih jh =>
    obtain ⟨L,x,D,rfl,ln,rn⟩:=split_exists l.fine.size r.fine.size M size
    let LL:=scanBack t x L
    let DD:=scanFrom t x D
    let PP:=scanBack t (L.reverse.foldl max x) P
    let RR:=scanFrom t (D.foldl max x) R
    let full:=P++(L++x::D)++R
    let pivot:=P.length+l.fine.size
    let next:=PP++LL++t::(DD++RR)
    have leftOld:Below t P.reverse := fun z zm=>old z (by simp [List.mem_reverse.mp zm])
    have rightOld:Below t R := fun z zm=>old z (by simp [zm])
    have ppay:PP.count t+potential PP ≤ potential P+2 := by
      have h:=scan_pay t (L.reverse.foldl max x) P.reverse leftOld
      simp only [PP,scanBack,List.count_reverse,potential_reverse]
      rw [potential_reverse] at h
      split at h <;> omega
    have rpay:RR.count t+potential RR ≤ potential R+2 := by
      have h:=scan_pay t (D.foldl max x) R rightOld
      change _≤_ at h
      dsimp only [RR];split at h <;> omega
    have row:searchAt t full pivot=next := by
      have h:=ordinary_row t P.reverse L x D R
      simpa [dict,full,pivot,next,PP,RR,LL,DD,outLeft,outRight,scanBack,ln,List.append_assoc] using h
    have price:(searchAt t full pivot).count t=
        1+LL.count t+DD.count t+PP.count t+RR.count t := by
      have h:=ordinary_row_price t P.reverse L x D R
      simpa [dict,full,pivot,PP,RR,LL,DD,outLeft,outRight,scanBack,ln,List.append_assoc] using h
    have lengths:PP.length=P.length ∧ LL.length=l.fine.size ∧ DD.length=r.fine.size := by
      simp [PP,LL,DD,scanBack,ln,rn]
    have nextOld : Below (t+1) next := by
      have a:= (advance_info t full [pivot] old).2
      simpa only [advance,List.length_singleton,Nat.cast_one,row] using a
    have small {z} (m:z∈next) : z≤t := by have :=nextOld z m;omega
    cases d with
    | false =>
      have big : next=(PP++LL++[t])++(DD++RR) := by simp [next,List.append_assoc]
      have padding:=pad_right (t+1) (PP++LL) t (DD++RR) (mixedWord l PP.length)
        (by intro i m; have :=mixedWord_member l PP.length m; simp [lengths.2.1];omega)
        (by simpa only [big,List.append_assoc] using nextOld)
        (fun z m=>small (by simp [next,List.mem_append.mp m]))
      have a:=partial_left_calls l r (t+1) PP LL DD RR t lengths.2.1
        (big ▸ nextOld)
        (ih PP LL [t] (t+1) lengths.2.1 (fun z m=>nextOld z (by
          simp only [next,List.mem_append,List.mem_cons] at m ⊢;tauto)))
        (fun Z oldZ=>jh Z DD RR (t+1+l.high.size) lengths.2.2 oldZ)
        (by simpa only [List.append_assoc] using padding)
      have split: (node l s false r).mixedWork t (L++x::D) =
        1+LL.count t+DD.count t+l.mixedWork (t+1) LL+r.mixedWork (t+1+l.high.size) DD := by
        simpa only [Bool.false_eq_true,ite_false,ite_true,LL,DD] using mixedWork_split l r s t false L D x ln
      dsimp only [PartialCharge,mixedWord,Bool.false_eq_true,ite_false,advance,searchCost] at a ⊢
      change (searchAt t full pivot).count t+_+_≤_
      rw [price,row,big,split]
      rw [lengths.1] at a
      simp only [fine,high,Tree.size] at a ⊢
      simp only [Bool.false_eq_true,ite_false]
      omega
    | true =>
      have big : next=(PP++LL)++([t]++DD++RR) := by simp [next,List.append_assoc]
      have padding:=pad_left (t+1) (PP++LL) t (DD++RR) (mixedWord r 1)
        (by intro i m; have h:=mixedWord_member r 1 m; simp only [List.length_append,lengths.2.2];omega)
        (by simpa only [big,List.append_assoc,List.cons_append,List.nil_append] using nextOld)
        (fun z m=>small (by simp only [next,List.mem_append,List.mem_cons] at m ⊢;tauto))
      rw [mixedWord_offset,List.length_append,lengths.2.1] at padding
      have a:=partial_right_calls l r (t+1) PP LL DD RR t lengths.2.1
        (big ▸ nextOld)
        (jh [t] DD RR (t+1) lengths.2.2 (fun z m=>nextOld z (by
          simp only [next,List.mem_append,List.mem_cons] at m ⊢;tauto)))
        (fun Z oldZ=>ih PP LL Z (t+1+r.high.size) lengths.2.1 oldZ)
        (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using padding)
      have split: (node l s true r).mixedWork t (L++x::D) =
        1+LL.count t+DD.count t+l.mixedWork (t+1+r.high.size) LL+r.mixedWork (t+1) DD := by
        simpa only [Bool.false_eq_true,ite_false,ite_true,LL,DD] using mixedWork_split l r s t true L D x ln
      dsimp only [PartialCharge,mixedWord,ite_true,advance,searchCost] at a ⊢
      change (searchAt t full pivot).count t+_+_≤_
      rw [price,row,big,split]
      rw [lengths.1] at a
      simp only [fine,high,Tree.size] at a ⊢
      simp only [ite_true]
      omega

/-- For arbitrary passive rank gaps and independently oriented daughter calls,
the genuine ordinary price is bounded by the completed split price plus six
times the dictionary width. -/
theorem mixed_price (F:Cut) (t:Int) (xs:List Int) (len:xs.length=F.fine.size) (old:Below t xs) :
    searchCost t xs (F.mixedWord 0) ≤ (F.mixedTimed t).cost xs + 6*F.fine.size := by
  have h:=partial_energy F [] xs [] t len (by simpa using old)
  simp only [PartialCharge,List.nil_append,List.append_nil,List.length_nil,potential,left_nil,
    List.reverse_nil,add_zero] at h
  have support:=F.high_size_le
  have completed:=F.mixedWork_le t xs
  omega

end
end DequeSplit.Fringe.Cut
