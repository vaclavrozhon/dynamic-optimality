import Geometry.IntervalPhasePlan

namespace DequeSplit.IntervalPhases
open DequePathSearch

private theorem prefix_cost (t : Int) (xs : List Int) (w : List Nat) (k:Nat) :
    searchCost t xs (w.take k) ≤ searchCost t xs w := by
  induction w generalizing t xs k with
  | nil=>simp [searchCost]
  | cons p w ih=>
    cases k with
    | zero=>simp [searchCost]
    | succ k=>simp only [List.take_succ_cons,searchCost];exact Nat.add_le_add_left (ih _ _ _) _

theorem Plan.left {C b n : Nat} {a r w u : List Nat} (legal:∀i∈w,i<n)
    (within:∀t:Int,∀xs:List Int,xs.length=n → Below t xs → searchCost t xs w≤C*n)
    (tail:Plan C a (b+n) r u) : Plan C (n::a) b r (w.map (a.sum+·)++u) := by
  let q:=w.map (flipRank n)
  have qleg:∀i∈q,i<n:=by
    intro i m;obtain ⟨j,jm,rfl⟩:=List.mem_map.mp m;have:=legal j jm;unfold flipRank;omega
  have qbound:∀t:Int,∀xs:List Int,xs.length=n → Below t xs → searchCost t xs q≤C*n := by
    intro t xs eq old
    have reflected:=cost_flip t xs.reverse w (by intro j jm;simpa [eq] using legal j jm)
    simpa [q,eq] using reflected.trans_le (within t xs.reverse (by simpa using eq) (by simpa [Below] using old))
  let N:=n+a.sum+b+r.sum
  have tails:Plan C r (b+n) a (u.map (flipRank N)):=by
    have e:r.sum+(b+n)+a.sum=N:=by dsimp [N];omega
    simpa only [e] using tail.mirror
  have raw:Plan C (n::a) b r ((q.map (r.sum+b+·)++u.map (flipRank N)).map (flipRank N)):=by
    simpa only [List.sum_cons,N] using (Plan.right qleg qbound tails).mirror
  have early : (q.map (r.sum+b+·)).map (flipRank N)=w.map (a.sum+·) :=by
    simp only [q,List.map_map]
    apply List.map_congr_left; intro z zm
    have:=legal z zm
    dsimp [N,flipRank];omega
  have finish:(u.map (flipRank N)).map (flipRank N)=u:=by
    rw [List.map_map]
    apply Eq.trans (b := u.map id) ?_ (List.map_id u)
    apply List.map_congr_left;intro z zm
    have:=tail.valid z zm
    dsimp [N,flipRank];omega
  simpa only [List.map_append,early,finish] using raw

theorem Plan.take {C a b r w} (p:Plan C a b r w) (k:Nat) : Plan C a b r (w.take k) := by
  induction p generalizing k with
  | stop=>simpa using (Plan.stop ..) 
  | @right a r w u b n legal within tail ih=>
    by_cases short:k≤w.length
    · rw [List.take_append_of_le_length (by simpa using short),←List.map_take]
      have head:=Plan.right (a:=a) (r:=r) (b:=b) (w:=w.take k)
        (fun j m=>legal j (List.take_subset k w m))
        (fun t xs eq old=>(prefix_cost t xs w k).trans (within t xs eq old)) (.stop ..)
      simpa using head
    · have full:(w.map (a.sum+b+·)).length≤k:=by simp;omega
      rw [List.take_append,List.take_of_length_le full,List.length_map]
      exact .right legal within (ih (k-w.length))
  | @mirror a r w b opposite ih=>
    rw [←List.map_take];exact (ih k).mirror

end DequeSplit.IntervalPhases
#print axioms DequeSplit.IntervalPhases.Plan.left
#print axioms DequeSplit.IntervalPhases.Plan.take
