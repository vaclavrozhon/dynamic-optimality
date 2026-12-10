import Audits.OscillatorFinite
import Audits.TraversalPattern

/-! One further row subdivision for a southeast terminal corner.
The core estimate comes from `Field.unrestricted_depth`. Partition
identities below are local versions of the finite engine's row and
column bookkeeping, whose helper lemmas are private in its module. -/
namespace DequeOscFinite
open DequeMatrix DequeOscMatrix
private theorem sum_eq (xs : List α) (f g : α→Nat) (h : ∀x∈xs, f x=g x) :
    total xs f=total xs g := by simp [total,List.map_congr_left h]

private theorem sum_add (xs : List α) (f g : α→Nat) :
    total xs (fun x=>f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total] at *; omega

private theorem sum_mul (xs : List α) (d : Nat) (f : α→Nat) :
    total xs (fun x=>d*f x)=d*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,Nat.mul_add] at *; omega

private theorem switch (xs : List α) (ys : List β) (f : α→β→Nat) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => simpa [total] using (sum_const ys 0).symm
  | cons x xs ih =>
    change total ys (f x)+total xs (fun x=>total ys (f x))=total ys (fun y=>f x y+_)
    rw [ih,sum_add]
    rfl

private theorem sum_filter (xs : List α) (p : α→Bool) (f : α→Nat) :
    total (xs.filter p) f=total xs (fun x=>if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [total,List.filter,e] at * <;> omega

private theorem point (xs : List Nat) (nd : xs.Nodup) (i v : Nat) :
    total xs (fun u=>if u=i then v else 0)=if i∈xs then v else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    change (if x=i then v else 0)+total xs (fun u=>if u=i then v else 0)=_
    rw [ih tail]; by_cases e : x=i <;> simp_all [eq_comm]


namespace Field
variable {rule : Rule}
private theorem part_iff {rows : List Nat} {owner : Nat→Nat} {u i : Nat} :
    u∈part rows owner i ↔ u∈rows ∧ owner u=i := by simp [part]

private theorem partition_total (rows : List Nat) (owner : Nat→Nat) (B : Nat)
    (valid : ∀u∈rows, owner u<B) (f : Nat→Nat) :
    total (List.range B) (fun i=>total (part rows owner i) f)=total rows f := by
  calc _=total (List.range B) (fun i=>total rows (fun u=>if i=owner u then f u else 0)) := by
         apply sum_eq; intro i _
         simp only [part,sum_filter,decide_eq_true_eq]
         exact sum_eq _ _ _ (by intro u _; by_cases e : i=owner u <;> simp_all [eq_comm])
       _=total rows (fun u=>total (List.range B) (fun i=>if i=owner u then f u else 0)) := switch _ _ _
       _=total rows f := sum_eq _ _ _ (by
         intro u hu; have loc := List.mem_range.mpr (valid u hu)
         simp [point,List.nodup_range,loc])

private theorem partition_len (rows : List Nat) (owner : Nat→Nat) (B : Nat) (valid : ∀u∈rows,owner u<B) :
    total (List.range B) (fun i=>(part rows owner i).length)=rows.length := by
  simpa [sum_const] using partition_total rows owner B valid (fun _=>1)

private theorem col_cover {k : Nat} (F : Field k rule) (rows cols : List Nat) (a b : Nat→Bool)
    (covers : ∀u∈rows,∀v∈cols,F.m u v → a v ∨ b v) :
    F.count rows cols ≤ F.count rows (cols.filter a)+F.count rows (cols.filter b) := by
  have bound := hit_split rows cols F.m (fun u v=>F.m u v && a v) (fun u v=>F.m u v && b v) (by
    intro u hu v hv hit; rcases covers _ hu _ hv hit with x | x <;> simp [x,hit])
  have eq (p : Nat→Bool) : hits rows cols (fun u v=>F.m u v && p v)=F.count rows (cols.filter p) := by
    unfold hits count
    apply sum_eq; intro u _
    simp only [List.filter_filter]
  exact eq a ▸ eq b ▸ bound

private def occurs {k : Nat} (F : Field k rule) (rows : List Nat) (owner : Nat→Nat) (i v : Nat) :=
  rows.any (fun u=>decide (owner u=i) && F.m u v)

private def forward {k : Nat} (F : Field k rule) (rows : List Nat) (owner : Nat→Nat) (i v : Nat) :=
  rows.any (fun u=>decide (i<owner u) && F.m u v)

private def finalCol {k : Nat} (F : Field k rule) (rows : List Nat) (owner : Nat→Nat) (i v : Nat) :=
  F.occurs rows owner i v && !F.forward rows owner i v

private theorem occurs_iff {k : Nat} {F : Field k rule} {rows : List Nat} {owner : Nat→Nat} {i v : Nat} :
    F.occurs rows owner i v ↔ ∃u∈rows,owner u=i ∧ F.m u v := by simp [occurs,List.any_eq_true]

private theorem forward_iff {k : Nat} {F : Field k rule} {rows : List Nat} {owner : Nat→Nat} {i v : Nat} :
    F.forward rows owner i v ↔ ∃u∈rows,i<owner u ∧ F.m u v := by simp [forward,List.any_eq_true]

private theorem unique_final {k : Nat} (F : Field k rule) (rows : List Nat) (owner : Nat→Nat)
    {i j v : Nat} (a : F.finalCol rows owner i v) (b : F.finalCol rows owner j v) : i=j := by
  have neq {x y : Nat} (lt : x<y) (cx : F.finalCol rows owner x v) (cy : F.finalCol rows owner y v) : False := by
    obtain ⟨u,hu,eq,hit⟩ := occurs_iff.mp (Bool.and_eq_true_iff.mp cy).1
    have fw : F.forward rows owner x v := forward_iff.mpr ⟨u,hu,eq ▸ lt,hit⟩
    simp [finalCol,fw] at cx
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (neq lt a b)
  · exact eq
  · exact False.elim (neq gt b a)

/-- A row interval of length at most B^d. The rows need not be dense. -/
private def groupNo (base w u : Nat) := (u-base)/w

private theorem in_group {rows : List Nat} {base B w : Nat} (ok : band rows base (B*w))
    (pw : 0<w) {u : Nat} (mem : u∈rows) :
    groupNo base w u<B ∧ base+groupNo base w u*w≤u ∧ u<base+groupNo base w u*w+w := by
  obtain ⟨lo,hi⟩ := ok u mem
  have floor := Nat.div_add_mod (u-base) w
  have md := Nat.mod_lt (u-base) pw
  rw [Nat.mul_comm w] at floor
  unfold groupNo
  exact ⟨(Nat.div_lt_iff_lt_mul pw).2 (by omega),by omega,by omega⟩

private theorem group_order {rows : List Nat} {base B w u z : Nat} (ok : band rows base (B*w))
    (pw : 0<w) (hu : u∈rows) (hz : z∈rows) (lt : groupNo base w u<groupNo base w z) : u<z := by
  have ubd := (in_group ok pw hu).2.2
  have zbd := (in_group ok pw hz).2.1
  have ord : (groupNo base w u+1)*w≤groupNo base w z*w := Nat.mul_le_mul_right w lt
  rw [Nat.succ_mul] at ord; omega

private theorem next_band {rows : List Nat} {base B w : Nat} (ok : band rows base (B*w))
    (pw : 0<w) (i : Nat) : band (part rows (groupNo base w) i) (base+i*w) w := by
  intro u hu; obtain ⟨pu,eq⟩ := part_iff.mp hu
  simpa [eq] using (in_group ok pw pu).2

private theorem unit_cost {k : Nat} (F : Field k rule) (rows cols : List Nat) (nd : rows.Nodup)
    (base : Nat) (ok : band rows base 1) : F.count rows cols≤cols.length := by
  apply singletons _ _ nd
  intro _ _ x hx y hy _ _
  have := ok x hx; have := ok y hy; omega

private def charge (a b : Nat) (rows cols : List Nat) := a*rows.length+b*cols.length

private theorem split_charge (B a b : Nat) (row col : Nat→ List Nat) (R C : Nat)
    (rs : total (List.range B) (fun i=>(row i).length)≤R)
    (cs : total (List.range B) (fun i=>(col i).length)≤C) :
    total (List.range B) (fun i=>charge a b (row i) (col i))≤a*R+b*C := by
  unfold charge; rw [sum_add,sum_mul,sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ rs) (Nat.mul_le_mul_left _ cs)

private theorem col_budget (B : Nat) (cols : List Nat) (test : Nat→Nat→Bool) :
    total (List.range B) (fun i=>(cols.filter (test i)).length)≤B*cols.length := by
  calc _≤total (List.range B) (fun _=>cols.length) := sum_le _ _ _ (fun _ _=>List.length_filter_le _ _)
       _=_ := by simp [sum_const,Nat.mul_comm]
private theorem maximum (xs : List Nat) (ne : xs≠[]) : ∃m∈xs, ∀v∈xs,v≤m := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases empty : xs=[]
    · subst xs; simp
    · obtain ⟨m,hm,top⟩ := ih empty
      by_cases keep : x≤m
      · refine ⟨m,List.mem_cons_of_mem _ hm,?_⟩
        intro v hv; rcases List.mem_cons.mp hv with e | h
        · exact e ▸ keep
        · exact top _ h
      · refine ⟨x,List.mem_cons_self,?_⟩
        intro v hv; rcases List.mem_cons.mp hv with e | h
        · omega
        · have := top _ h; omega

private theorem count_empty {k : Nat} (F : Field k rule) (rows : List Nat) : F.count rows []=0 := by
  simp [count,sum_const]


private theorem corner_submatrix {k : Nat} (F : Field k AvoidsCorner) (rows cols : List Nat)
    (h : Mark F.m F.r F.c) (later : ∀u∈rows,u<h.row) (right : ∀v∈cols,v<h.col) :
    ∃S : Field k,S.count rows cols=F.count rows cols := by
  classical
  let mat : Matrix := fun u v=>decide (u∈rows ∧ v∈cols) && F.m u v
  have present {u v : Nat} (p : mat u v) : u∈rows ∧ v∈cols ∧ F.m u v := by
    obtain ⟨t,z⟩:=Bool.and_eq_true_iff.mp p
    obtain ⟨a,b⟩:=of_decide_eq_true t
    exact ⟨a,b,z⟩
  let lift (z : Mark mat F.r F.c) : Mark F.m F.r F.c :=
    ⟨z.row,z.col,z.rowBound,z.colBound,(present z.hit).2.2⟩
  have limits (z : Mark mat F.r F.c) : (lift z).row<h.row ∧ (lift z).col<h.col :=
    ⟨later _ (present z.hit).1,right _ (present z.hit).2.1⟩
  let S : Field k := {
    m:=mat, r:=F.r, c:=F.c
    valid:=fun _ _ p=>F.valid _ _ (present p).2.2
    excludes:=by
      intro G eq
      let translated : Pattern (fun z : Mark F.m F.r F.c=>z.row) (fun z=>z.col) :=G.transport lift (fun _ _ lt=>lt) (fun _ _ lt=>lt)
      let extended : CornerPattern (fun z : Mark F.m F.r F.c=>z.row) (fun z=>z.col) := {
        toPattern:=translated, corner:=h
        cornerCol:=(limits G.guard).2
        afterMiddle:=(limits G.afterCenter).1
        afterSides:=by
          intro a ha
          obtain ⟨b,_,rfl⟩:=List.mem_map.mp ha
          exact (limits b.2).1 }
      apply F.excludes extended
      simpa [extended,translated,Pattern.transport] using eq }
  refine ⟨S,?_⟩
  apply sum_eq; intro u hu
  have eq : cols.filter (S.m u)=cols.filter (F.m u) := by
    apply List.filter_congr; intro v hv; simp [S,mat,hu,hv]
  rw [eq]

private theorem shared_corner_cost {k : Nat} (F : Field k AvoidsCorner)
    (B d : Nat) (pos : 0<B) (rows cols : List Nat) (nd : rows.Nodup)
    (sort : cols.Pairwise (·<·)) (base : Nat) (loc : band rows base (B^d))
    (future : ∀x∈cols,∃z : Mark F.m F.r F.c, z.col=x ∧ ∀u∈rows,u<z.row) :
    F.count rows cols ≤ (d+1)^2*charge (2*k+3) (2*B*B) rows cols := by
  by_cases nil : cols=[]
  · subst cols; simp [count_empty]
  obtain ⟨v,hv,top⟩:=maximum cols nil
  obtain ⟨h,high,later⟩:=future v hv
  let lower:=cols.filter (fun x=>decide (x<v))
  have sorted : lower.Pairwise (·<·):=List.Pairwise.filter _ sort
  obtain ⟨S,same⟩:=F.corner_submatrix rows lower h later
    (fun x hx=>high ▸ of_decide_eq_true (List.mem_filter.mp hx).2)
  have fee:=S.unrestricted_depth B pos d rows lower nd sorted base loc
  change S.count rows lower≤(d+1)^2*charge (2*k+2) (2*B*B) rows lower at fee
  rw [same] at fee
  have mid : F.count rows (cols.filter (fun x=>decide (x=v))) ≤ rows.length := by
    have unit : (cols.filter (fun x=>decide (x=v))).length≤1 := by
      have ndc : (cols.filter (fun x=>decide (x=v))).Nodup:=(sort.imp Nat.ne_of_lt).filter _
      have sub : cols.filter (fun x=>decide (x=v)) ⊆ [v] := by
        intro x hx; simpa using of_decide_eq_true (List.mem_filter.mp hx).2
      simpa using ndc.length_le_of_subset sub
    have bound:=sum_le rows (fun i=>((cols.filter (fun x=>decide (x=v))).filter (F.m i)).length)
      (fun _=>1) (fun i _=>Nat.le_trans (List.length_filter_le _ _) unit)
    simpa [count,sum_const] using bound
  have split:=F.col_cover rows cols (fun x=>decide (x<v)) (fun x=>decide (x=v)) (by
    intro u _ x hx _; have :=top x hx
    simp only [decide_eq_true_eq]; omega)
  change F.count rows cols≤F.count rows lower+_ at split
  have sz : lower.length≤cols.length:=List.length_filter_le _ _
  have lc:=Nat.mul_le_mul_left (2*B*B) sz
  have mult : 1≤(d+1)^2:=Nat.one_le_pow _ _ (by omega)
  have rowfee:=Nat.mul_le_mul_right rows.length mult
  simp only [Nat.one_mul] at rowfee
  have scale:=Nat.mul_le_mul_left ((d+1)^2)
    (Nat.add_le_add_left lc ((2*k+2)*rows.length))
  unfold charge at *
  rw [show 2*k+3=(2*k+2)+1 by omega,Nat.add_mul,Nat.one_mul,
      show (2*k+2)*rows.length+rows.length+2*B*B*cols.length=
      ((2*k+2)*rows.length+2*B*B*cols.length)+rows.length by omega,Nat.mul_add]
  omega

/-- At each row split a column is retained only in its last occupied
child. Every other active child has a later witness for that column. -/
theorem corner_depth {k : Nat} (F : Field k AvoidsCorner) (B : Nat) (pos : 0<B)
    (d : Nat) (rows cols : List Nat) (nd : rows.Nodup) (sort : cols.Pairwise (·<·))
    (base : Nat) (loc : band rows base (B^d)) :
    F.count rows cols≤(d+1)^3*charge (2*k+3) (2*B*B*B) rows cols := by
  induction d generalizing rows cols base with
  | zero =>
    have one:=F.unit_cost rows cols nd base (by simpa using loc)
    have more:=Nat.mul_le_mul_right cols.length (show 1≤2*B*B*B from Nat.mul_pos (Nat.mul_pos (by omega) pos) pos)
    simp only [Nat.one_mul] at more
    simp only [Nat.zero_add,Nat.one_pow,Nat.one_mul,charge]; omega
  | succ d ih =>
    let w:=B^d
    let owner:=groupNo base w
    have pw : 0<w:=Nat.pow_pos pos
    have span : band rows base (B*w) := by simpa [w,Nat.pow_succ,Nat.mul_comm] using loc
    let row:=part rows owner
    let col:=fun i=>cols.filter (F.finalCol rows owner i)
    let share:=fun i=>cols.filter (F.forward rows owner i)
    have inside (u : Nat) (hu : u∈rows) : owner u<B := (in_group span pw hu).1
    have rsum:=partition_len rows owner B inside
    have csum : total (List.range B) (fun i=>(col i).length)≤cols.length :=
      singletons _ _ List.nodup_range _ (fun _ _ _ _ _ _ a b=>F.unique_final rows owner a b)
    have pay (i : Nat) :
        F.count (row i) (share i)≤(d+1)^2*charge (2*k+3) (2*B*B) (row i) (share i) := by
      apply F.shared_corner_cost B d pos _ _ (List.filter_sublist.nodup nd)
        (List.Pairwise.filter _ sort) (base+i*w) (next_band span pw i)
      intro x hx
      obtain ⟨v,hv,later,hit⟩:=forward_iff.mp (List.mem_filter.mp hx).2
      refine ⟨F.mark v x hit,rfl,?_⟩
      intro u hu
      obtain ⟨ru,iu⟩:=part_iff.mp hu
      apply group_order span pw ru hv
      change owner u<owner v
      change owner u=i at iu
      rw [iu]; exact later
    have keep (i : Nat) :
        F.count (row i) (col i)≤(d+1)^3*charge (2*k+3) (2*B*B*B) (row i) (col i) :=
      ih _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort) (base+i*w) (next_band span pw i)
    have each (i : Nat) (_ : i∈List.range B) :
        F.count (row i) cols ≤ (d+1)^2*charge (2*k+3) (2*B*B) (row i) (share i)+
          (d+1)^3*charge (2*k+3) (2*B*B*B) (row i) (col i) := by
      have split:=F.col_cover (row i) cols (F.forward rows owner i) (F.finalCol rows owner i) (by
        intro u hu x _ hit
        obtain ⟨inR,same⟩:=part_iff.mp hu
        have seen:=occurs_iff.mpr ⟨u,inR,same,hit⟩
        by_cases adv : F.forward rows owner i x <;> simp [finalCol,seen,adv])
      exact Nat.le_trans split (Nat.add_le_add (pay i) (keep i))
    have whole:=sum_le (List.range B) _ _ each
    rw [sum_add,sum_mul,sum_mul] at whole
    have partitions:=partition_total rows owner B inside (fun u=>(cols.filter (F.m u)).length)
    change total (List.range B) (fun i=>F.count (row i) cols)=F.count rows cols at partitions
    rw [partitions] at whole
    have sh:=split_charge B (2*k+3) (2*B*B) row share rows.length (B*cols.length)
      (Nat.le_of_eq rsum) (col_budget B cols _)
    have rest:=split_charge B (2*k+3) (2*B*B*B) row col rows.length cols.length (Nat.le_of_eq rsum) csum
    let Q:=charge (2*k+3) (2*B*B*B) rows cols
    have sh' : total (List.range B) (fun i=>charge (2*k+3) (2*B*B) (row i) (share i))≤Q := by
      simpa [Q,charge,Nat.mul_assoc] using sh
    have paid:=Nat.le_trans whole (Nat.add_le_add (Nat.mul_le_mul_left ((d+1)^2) sh')
      (Nat.mul_le_mul_left ((d+1)^3) rest))
    change F.count rows cols≤(d+1)^2*Q+(d+1)^3*Q at paid
    change F.count rows cols≤(d+2)^3*Q
    have increase : (d+1)^2+(d+1)^3≤(d+2)^3 := by
      calc (d+1)^2+(d+1)^3=(d+1)^2*(d+2) := by
             rw [Nat.pow_succ (d+1) 2,show d+2=(d+1)+1 by omega,Nat.mul_succ ((d+1)^2) (d+1)];omega
           _ ≤ (d+2)^2*(d+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
           _ = _ := (Nat.pow_succ (d+2) 2).symm
    exact Nat.le_trans paid (by simpa [Nat.add_mul] using Nat.mul_le_mul_right Q increase)

end Field
end DequeOscFinite
