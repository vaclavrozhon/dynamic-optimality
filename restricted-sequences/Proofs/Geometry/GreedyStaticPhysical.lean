import Geometry.GreedyStaticHistory

/-! Two genuine executions start from concrete trees. Their geometry
contains exactly the same positive points after aligning row numbers. -/
namespace DequeGeometry.GreedyStatic
open DequePathSearch
noncomputable section
open Classical

theorem source_self (T : SearchTree) {x : Int} (ord : T.Ordered) (present : x∈T.inorder) : x∈T.searchPath x :=
  (T.mark_iff_path ord 0 _ _ present).mp (source_mark present)

theorem word_list (xs : List Int) : (List.range xs.length).map (word xs)=xs := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp [word,List.getElem?_eq_getElem k]

theorem legal_pruned (T : SearchTree) (ord : T.Ordered) (xs : List Int) (legal : ∀x∈xs,x∈T.inorder) :
    ∀x∈xs,x∈(T.prune xs).inorder :=
  fun x m=>(T.prune_mem xs x).mpr ⟨x,m,source_self T ord (legal x m)⟩

theorem translated_profile (T : SearchTree) (a b : Int) (w : Nat→Int) (t : Nat) (z : Int) :
    heights (fun v=>v∈T.inorder) (T.top b) b w t z=
      heights (fun v=>v∈T.inorder) (T.top a) a w t z+(b-a) := by
  have shift:=heights_translate (fun v=>v∈T.inorder) (T.top a) a (b-a) w t z
  have input : (fun k=>T.top a k + (b-a))=T.top b:=by funext k;unfold SearchTree.top;omega
  rw [input,show a+(b-a)=b from by omega] at shift
  exact shift

theorem actual_rows_agree (T : SearchTree) (ord : T.Ordered) (xs : List Int) (legal : ∀x∈xs,x∈T.inorder)
    {G G' : History} {a b : Nat} (old : SamePast T.height T.initialHistory G)
    (whole : HistoryRun G T.inorder T.height (xs.map T.inorder.idxOf) a)
    (small : SamePast (T.prune xs).height (T.prune xs).initialHistory G')
    (restricted : HistoryRun G' (T.prune xs).inorder (T.prune xs).height (xs.map (T.prune xs).inorder.idxOf) b) :
    (∀i,i≤xs.length→∀z,z∈(T.prune xs).inorder →
       value G' ((T.prune xs).height+i) z=value G (T.height+i) z + ((T.prune xs).height:Int)-T.height) ∧
    (∀i,i<xs.length→∀z,G.mark z (T.height+i) ↔ G'.mark z ((T.prune xs).height+i)) := by
  let P:=T.prune xs
  have all (i) (it : i≤xs.length) :
      (∀z∈P.inorder,heights (fun v=>v∈T.inorder) (T.top T.height) T.height (word xs) i z =
        heights (fun v=>v∈P.inorder) (P.top T.height) T.height (word xs) i z) ∧
      (i<xs.length→∀z,Mark (fun v=>v∈T.inorder)
        (heights (fun v=>v∈T.inorder) (T.top T.height) T.height (word xs) i) (word xs i) z ↔
        Mark (fun v=>v∈P.inorder) (heights (fun v=>v∈P.inorder) (P.top T.height) T.height (word xs) i) (word xs i) z) :=by
    have ok (j) (jt : j<xs.length) : word xs j∈T.inorder:=by
      simp only [word,List.getElem?_eq_getElem jt,Option.getD_some]
      exact legal _ (List.getElem_mem jt)
    simpa only [word_list,P] using T.native_contraction ord T.height (word xs) xs.length ok i it
  have ren (i) : heights (fun v=>v∈P.inorder) (P.top P.height) P.height (word xs) i =
      fun z=>heights (fun v=>v∈P.inorder) (P.top T.height) T.height (word xs) i z + ((P.height:Int)-T.height) :=
    funext (translated_profile P _ _ _ i)
  have S:=legal_pruned T ord xs legal
  constructor
  · intro i it z zm
    have R:=(real_from_initial T ord xs legal old whole i it).1 z ((T.prune_sublist xs).subset zm)
    have Q:=(real_from_initial P (T.prune_ordered ord xs) xs S small restricted i it).1 z zm
    rw [Q,R,(all i it).1 z zm,ren]
    dsimp only;change _ = _+(P.height:Int)-T.height;omega
  · intro i it z
    rw [(real_from_initial T ord xs legal old whole i (by omega)).2 it z,
      (real_from_initial P (T.prune_ordered ord xs) xs S small restricted i (by omega)).2 it z,
      (all i (by omega)).2 it z,ren,mark_translate]

private theorem actual_card_le {G G' : History} {k l : List Int} {s u : Nat}
    {r r' : List Nat} {c d : Nat} (left : HistoryRun G k s r c) (right : HistoryRun G' l u r' d)
    (n : r.length=r'.length) (sub : ∀i,i<r.length→∀z,G.mark z (s+i) → G'.mark z (u+i)) : c≤d := by
  obtain ⟨A,an,ac,am⟩:=left.mark_cardinality
  obtain ⟨B,bn,bc,bm⟩:=right.mark_cardinality
  let map (p:Nat×Int):Nat×Int:=(u+(p.1-s),p.2)
  have mnd : (A.map map).Nodup:=by
    apply List.pairwise_map.mpr
    apply an.imp_of_mem
    intro a b aa bb ne eq
    obtain ⟨sa,_,_⟩:=(am a.1 a.2).mp aa
    obtain ⟨sb,_,_⟩:=(am b.1 b.2).mp bb
    have same:=Prod.mk.inj eq
    apply ne
    exact Prod.ext (by omega) same.2
  have inside : A.map map ⊆ B:=by
    intro p pm
    obtain ⟨q,qm,rfl⟩:=List.mem_map.mp pm
    obtain ⟨lo,hi,m⟩:=(am q.1 q.2).mp qm
    apply (bm _ _).mpr
    have ix : q.1-s<r.length:=by omega
    exact ⟨by omega,by omega,sub _ ix _ (by simpa only [show s+(q.1-s)=q.1 from by omega] using m)⟩
  simpa only [List.length_map,ac,bc] using mnd.length_le_of_subset inside

theorem cost_eq_of_rows {G G' : History} {k l : List Int} {s u : Nat}
    {r r' : List Nat} {c d : Nat} (left : HistoryRun G k s r c) (right : HistoryRun G' l u r' d)
    (n : r.length=r'.length) (same : ∀i,i<r.length→∀z,G.mark z (s+i) ↔ G'.mark z (u+i)) : c=d := by
  have cd:=actual_card_le left right n (fun i ti z=>(same i ti z).mp)
  have dc:=actual_card_le right left n.symm (fun i ti z=>(same i (by omega) z).mpr)
  omega

theorem genuine_contraction (T : SearchTree) (ord : T.Ordered) (xs : List Int) (legal : ∀x∈xs,x∈T.inorder) :
    let P:=T.prune xs
    ∃ G G' c,SamePast T.height T.initialHistory G ∧ SamePast P.height P.initialHistory G' ∧
      HistoryRun G T.inorder T.height (xs.map T.inorder.idxOf) c ∧
      HistoryRun G' P.inorder P.height (xs.map P.inorder.idxOf) c ∧
      (∀i,i≤xs.length→∀z,z∈P.inorder → value G' (P.height+i) z=value G (T.height+i) z+(P.height:Int)-T.height) ∧
      (∀i,i<xs.length→∀z,G.mark z (T.height+i) ↔ G'.mark z (P.height+i)) := by
  let P:=T.prune xs
  have make (U : SearchTree) (order : U.Ordered) (ok : ∀x∈xs,x∈U.inorder) :=
    realize_searches U.initialHistory U.height U.inorder (U.initial_dictionary order) (xs.map U.inorder.idxOf)
      (by intro i m;obtain ⟨x,xm,rfl⟩:=List.mem_map.mp m;exact List.idxOf_lt_length_of_mem (ok x xm))
  obtain ⟨G,c,past,run,_⟩:=make T ord legal
  obtain ⟨G',d,prev,small,_⟩:=make P (T.prune_ordered ord xs) (legal_pruned T ord xs legal)
  obtain ⟨state,rows⟩:=actual_rows_agree T ord xs legal past run prev small
  have cd:=actual_card_le run small (by simp) (fun i ti z=> (rows i (by simpa using ti) z).mp)
  have dc:=actual_card_le small run (by simp) (fun i ti z=> (rows i (by simpa using ti) z).mpr)
  have eq : d=c:=by omega
  exact ⟨G,G',c,past,prev,run,eq ▸ small,state,rows⟩

#print axioms genuine_contraction
end
end DequeGeometry.GreedyStatic
