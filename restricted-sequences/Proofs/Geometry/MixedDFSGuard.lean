import Geometry.PassiveExecution

/-! Restore untouched exterior keys behind a dominating guard throughout any
word staying on its other side. The literal final arrays and costs agree. -/
namespace DequeSplit.Mixed
open DequeHeights DequePathSearch

private theorem ray (t h g : Int) (R e : List Int) (old : g<t) (wall : ∀z∈e,z≤g) :
    ∃j : Int, g≤j ∧ scanFrom t h (R++g::e)=scanFrom t h R++j::e ∧
      scanFrom t h (R++[g])=scanFrom t h R++[j] := by
  let k:=R.foldl max h
  by_cases selected:k<g
  · refine ⟨t,old.le,?_,?_⟩
    · rw [scan_append]
      simp [scanFrom,←show k=R.foldl max h from rfl,selected,scanFrom_le t g e wall]
    · rw [scan_append];simp [scanFrom,←show k=R.foldl max h from rfl,selected]
  · have low:∀z∈e,z≤k:=by intro z m;have:=wall z m;omega
    refine ⟨g,le_rfl,?_,?_⟩
    · rw [scan_append];simp [scanFrom,←show k=R.foldl max h from rfl,selected,scanFrom_le t k e low]
    · rw [scan_append];simp [scanFrom,←show k=R.foldl max h from rfl,selected]

theorem pad_right (t : Int) (d : List Int) (g : Int) (s : List Int) (w : List Nat)
    (valid : ∀i∈w,i<d.length) (fresh : Below t (d++[g]++s)) (guard : ∀x∈s,x≤g) :
    advance t (d++[g]++s) w=advance t (d++[g]) w++s ∧
    searchCost t (d++[g]++s) w=searchCost t (d++[g]) w := by
  induction w generalizing t d g with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    have ri:=valid i (by simp)
    obtain ⟨L,x,R,rfl,li,_⟩:=split_exists i ((d.length-i)-1) d (by omega)
    subst i
    have gt:=fresh g (by simp)
    obtain ⟨j,gj,wide,short⟩:=ray t x g R s gt guard
    let D:=searchRow t L x R
    have rows:
        searchAt t (((L++x::R)++[g])++s) L.length=D++[j]++s ∧
        searchAt t ((L++x::R)++[g]) L.length=D++[j] := by
      constructor
      · rw [show (L++x::R)++[g]++s=L++x::(R++g::s) by simp,searchAt_split]
        simp [D,searchRow,wide]
      · rw [show (L++x::R)++[g]=L++x::(R++[g]) by simp,searchAt_split]
        simp [D,searchRow,short]
    have dlen:D.length=(L++x::R).length:=by simp [D,searchRow]
    have next:Below (t+1) (D++[j]++s):=by
      rw [←rows.1,show (L++x::R)++[g]++s=L++x::(R++g::s) by simp,searchAt_split]
      apply DequeSplit.PassiveFrontier.act_below
      simpa [List.append_assoc] using fresh
    obtain ⟨state,cost⟩:=ih (t+1) D j (fun a m=>dlen ▸ valid a (by simp [m])) next
      (fun a m=>(guard a m).trans gj)
    have zero:s.count t=0:=List.count_eq_zero.mpr (fun m=>(lt_irrefl t) (fresh t (by simp [m])))
    simp only [advance,searchCost,rows.1,rows.2,state,cost,List.count_append,zero,Nat.add_zero,and_self,eq_self]

theorem pad_left (t : Int) (s : List Int) (g : Int) (d : List Int) (w : List Nat)
    (valid : ∀i∈w,0<i ∧ i<1+d.length) (fresh : Below t (s++g::d)) (guard : ∀x∈s,x≤g) :
    advance t (s++g::d) (w.map (s.length+·))=s++advance t (g::d) w ∧
    searchCost t (s++g::d) (w.map (s.length+·))=searchCost t (g::d) w := by
  induction w generalizing t d g with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    have ⟨ipos,ival⟩:=valid i (by simp)
    obtain ⟨L,x,R,rfl,li,_⟩:=split_exists (i-1) (d.length-(i-1)-1) d (by omega)
    have idx:i=(g::L).length:=by simp;omega
    have idxs:s.length+i=(s++g::L).length:=by rw [idx,List.length_append]
    have gt:=fresh g (by simp)
    obtain ⟨j,gj,wide,short⟩:=ray t x g L.reverse s.reverse gt (fun a m=>guard a (List.mem_reverse.1 m))
    let D:=searchRow t L x R
    have rows:
        searchAt t (s++g::(L++x::R)) (s.length+i)=s++j::D ∧
        searchAt t (g::(L++x::R)) i=j::D := by
      constructor
      · rw [idxs,show s++g::(L++x::R)=(s++g::L)++x::R by simp,searchAt_split]
        have eq:(s++g::L).reverse=L.reverse++g::s.reverse:=by simp
        simp [D,searchRow,eq,wide]
      · rw [idx,show g::(L++x::R)=(g::L)++x::R by simp,searchAt_split]
        simp [D,searchRow,short]
    have len:D.length=(L++x::R).length:=by simp [D,searchRow]
    have next:Below (t+1) (s++j::D):=by
      rw [←rows.1,idxs,show s++g::(L++x::R)=(s++g::L)++x::R by simp,searchAt_split]
      apply DequeSplit.PassiveFrontier.act_below
      simpa [List.append_assoc] using fresh
    obtain ⟨state,cost⟩:=ih (t+1) j D (fun a m=>len ▸ valid a (by simp [m])) next
      (fun a m=>(guard a m).trans gj)
    have zero:s.count t=0:=List.count_eq_zero.mpr (fun m=>(lt_irrefl t) (fresh t (by simp [m])))
    simp only [List.map_cons,advance,searchCost,rows.1,rows.2,state,cost,List.count_append,zero,Nat.zero_add,and_self,eq_self]

#print axioms pad_right
#print axioms pad_left
end DequeSplit.Mixed
