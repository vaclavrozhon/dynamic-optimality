import SplayLaminar.PhysicalArm

/-! Reflect a decreasing upper cutoff and its genuine search word into a
minimum arm, then convert every charged visit back to its original physical key. -/
namespace SplayLaminar.ArmWord
open DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed DequeSplay.RightCompiler
open SplayTraversal.Fringe SplayTraversal.Physical BinaryTree SplayTree Finset Classical
noncomputable section

private theorem reflected_footprint {N lo hi : Nat} (T : BinaryTree Nat)
    (bd : ∀k∈T,k≤N) (ln : lo≤N) (hn : hi≤N) :
    (((invT N T).toKeyList).filter (inRange (N-hi) (N-lo))).length =
      (T.toKeyList.filter (inRange lo hi)).length := by
  rw [inv_keys,List.filter_map,List.length_map]
  have same : (T.toKeyList.reverse.filter (inRange (N-hi) (N-lo) ∘ (N-·))) =
      T.toKeyList.reverse.filter (inRange lo hi) := by
    apply List.filter_congr
    intro k h
    have kn := bd k (mem_iff_mem_toKeyList.2 (List.mem_reverse.1 h))
    simp only [Function.comp_apply,inRange,decide_eq_decide]
    omega
  rw [same,List.filter_reverse,List.length_reverse]

theorem actual_max_block {C n N : Nat} (primitive : Summable C) (T : BinaryTree Nat) (w : Fin n→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (bound : ∀k∈T,k≤N) (hi : Fin (n+1)→Nat)
    (lo : Nat) (ownTax : Fin n→Nat) (loN : lo≤N) (hiN : ∀i,hi i≤N)
    (a b : Fin (n+1)) (ab : a≤b)
    (stable : ∀i∈during a b,(w i<lo ∨ hi i.castSucc<w i) → hi i.succ=hi i.castSucc)
    (rightIdle : ∀i∈during a b,hi i.castSucc<w i → rowHits T w i lo (hi i.castSucc)=[])
    (own : ∀i∈during a b,lo≤w i → w i≤hi i.castSucc → hi i.succ=w i-1 ∧ 0<w i ∧
      ∃m : NearMatch,m.before=clip (N-w i) (N-lo) (invT N (splaySeq T w i.castSucc)) ∧
        m.after=clip (N-w i+1) (N-lo) (invT N (splaySeq T w i.succ)) ∧
        m.sourceName=N-w i ∧ m.singles≤ownTax i) :
    (∑i∈during a b,(rowHits T w i lo (hi i.castSucc)).length) ≤ (32*C+1)*
      ((T.toKeyList.filter (inRange lo (hi a))).length+
        ∑i∈during a b,if w i<lo then (rowHits T w i lo (hi i.castSucc)).length else
          if w i≤hi i.castSucc then ownTax i else 0) := by
  let v := fun i : Fin n => N-w i
  let A := invT N T
  let cut := fun i : Fin (n+1) => N-hi i
  have wn i := bound (w i) (has i)
  have bound' (j : Fin (n+1)) : ∀k∈splaySeq T w j,k≤N := by
    intro k h
    have z := mem_iff_mem_toKeyList.1 h
    rw [seq_keys] at z
    exact bound k (mem_iff_mem_toKeyList.2 z)
  have seq (j : Fin (n+1)) : splaySeq A v j = invT N (splaySeq T w j) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [splaySeq_succ,splaySeq_succ,ih]
      exact inv_splay (wn i) (bound' _)
  have keys (i : Fin n) : v i∈A := by
    change N-w i∈invT N T
    rw [mem_iff_mem_toKeyList,inv_keys]
    exact List.mem_map.2 ⟨w i,List.mem_reverse.2 (mem_iff_mem_toKeyList.1 (has i)),rfl⟩
  have hits (i : Fin n) :
      (rowHits A v i (cut i.castSucc) (N-lo)).length =
        (rowHits T w i lo (hi i.castSucc)).length := by
    unfold rowHits
    rw [seq]
    simpa [cut,v] using congrArg List.length (inv_hits (splaySeq T w i.castSucc) (wn i) (hiN _) loN (bound' _))
  have left (i : Fin n) : v i<cut i.castSucc ↔ hi i.castSucc<w i := by
    dsimp [v,cut];have := wn i;have := hiN i.castSucc;omega
  have right (i : Fin n) : N-lo<v i ↔ w i<lo := by
    dsimp [v];have := wn i;omega
  have middle (i : Fin n) : cut i.castSucc≤v i ↔ w i≤hi i.castSucc := by
    simpa only [not_lt] using not_congr (left i)
  have stat (i : Fin n) (hn : i∈during a b) (o : v i<cut i.castSucc ∨ N-lo<v i) :
      cut i.succ=cut i.castSucc := by
    have e := stable i hn (o.elim (fun h=>Or.inr ((left i).1 h)) (fun h=>Or.inl ((right i).1 h)))
    simp [cut,e]
  have idle (i : Fin n) (hn : i∈during a b) (o : v i<cut i.castSucc) :
      rowHits A v i (cut i.castSucc) (N-lo)=[] := by
    apply List.length_eq_zero_iff.1
    rw [hits,rightIdle i hn ((left i).1 o)]
    rfl
  have active (i : Fin n) (hn : i∈during a b) (lower : cut i.castSucc≤v i) (upper : v i≤N-lo) :
      cut i.succ=v i+1 ∧ ∃m : NearMatch,m.before=clip (v i) (N-lo) (splaySeq A v i.castSucc) ∧
         m.after=clip (v i+1) (N-lo) (splaySeq A v i.succ) ∧ m.sourceName=v i ∧ m.singles≤ownTax i := by
    have l : lo≤w i := by by_contra! h;exact (right i |>.2 h).not_ge upper
    obtain ⟨mv,pos,m,pre,post,src,tax⟩ := own i hn l ((middle i).1 lower)
    refine ⟨?_,m,?_,?_,src,tax⟩
    · dsimp [cut,v];rw [mv];have := wn i;omega
    · rwa [seq]
    · rwa [seq]
  have paid := actual_min_block primitive A v (inv_bst bst bound) keys cut (N-lo) ownTax a b ab stat idle active
  have size := reflected_footprint T bound loN (hiN a)
  change (A.toKeyList.filter (inRange (cut a) (N-lo))).length=_ at size
  simpa only [hits,size,right,middle] using paid

#print axioms actual_max_block
end
end SplayLaminar.ArmWord
