import Audits.OscillatorFamily

/-! Finite row-splitting proof for the relaxed oscillator.
A common guard for each lower-column part comes from an earlier row child.
The surviving upper-column parts in distinct children have disjoint supports. -/
namespace DequeOscFinite
open DequeMatrix DequeOscMatrix

def total (xs : List α) (f : α→Nat) := (xs.map f).sum

private theorem sum_eq (xs : List α) (f g : α→Nat) (h : ∀x∈xs, f x=g x) :
    total xs f=total xs g := by simp [total,List.map_congr_left h]

theorem sum_le (xs : List α) (f g : α→Nat) (h : ∀x∈xs, f x≤g x) :
    total xs f≤total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun y hy=>h _ (List.mem_cons_of_mem _ hy)))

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

theorem sum_const (xs : List α) (a : Nat) : total xs (fun _=>a)=a*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,Nat.mul_succ] at *; omega

private theorem switch (xs : List α) (ys : List β) (f : α→β→Nat) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => simpa [total] using (sum_const ys 0).symm
  | cons x xs ih =>
    change total ys (f x)+total xs (fun x=>total ys (f x))=total ys (fun y=>f x y+_)
    rw [ih,sum_add]
    rfl

def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem count_filter (xs : List α) (p : α→Bool) :
    (xs.filter p).length=total xs (fun x=>bit (p x=true)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [total,List.filter,bit,e] at * <;> omega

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

private theorem unique_sum {xs : List Nat} (nd : xs.Nodup) {p : Nat→Bool}
    (uniq : ∀x∈xs, ∀y∈xs, p x → p y → x=y) :
    total xs (fun u=>bit (p u=true))≤1 := by
  classical
  by_cases some : ∃x∈xs,p x
  · obtain ⟨a,ha,yes⟩ := some
    have eq := sum_eq xs (fun u=>bit (p u=true)) (fun u=>if u=a then 1 else 0) (by
      intro u hu
      by_cases e : p u=true
      · simp [bit,uniq u hu a ha e yes,yes]
      · have d : u≠a := by intro v; subst u; contradiction
        simp [bit,e,d])
    rw [eq,point xs nd a 1]; simp [ha]
  · have eq := sum_eq xs (fun u=>bit (p u=true)) (fun _=>0) (by
      intro x hx; have no : p x≠true := fun yes=>some ⟨x,hx,yes⟩; simp [bit,no])
    rw [eq,sum_const]; simp

theorem singletons (xs : List Nat) (ys : List Nat) (nd : xs.Nodup) (p : Nat→Nat→Bool)
    (unique : ∀ y∈ys, ∀x∈xs, ∀z∈xs, p x y → p z y → x=z) :
    total xs (fun x=>(ys.filter (p x)).length)≤ys.length := by
  calc _=total xs (fun x=>total ys (fun y=>bit (p x y=true))) := sum_eq _ _ _ (fun x _=>count_filter ys (p x))
       _=total ys (fun y=>total xs (fun x=>bit (p x y=true))) := switch _ _ _
       _≤total ys (fun _=>1) := sum_le _ _ _ (fun y hy=>unique_sum nd (unique y hy))
       _=_ := by simp [sum_const]

abbrev Rule := Nat → Matrix → Nat → Nat → Prop

structure Field (k : Nat) (rule : Rule := Avoids) where
  m : Matrix
  r : Nat
  c : Nat
  valid : ∀u v, m u v → u<r ∧ v<c
  excludes : rule k m r c

namespace Field
variable {rule : Rule}

def mark {k : Nat} (F : Field k rule) (u v : Nat) (h : F.m u v) : Mark F.m F.r F.c :=
  ⟨u,v,(F.valid u v h).1,(F.valid u v h).2,h⟩

def count {k : Nat} (F : Field k rule) (rows cols : List Nat) : Nat :=
  total rows (fun u=>(cols.filter (F.m u)).length)

def common {k : Nat} (F : Field k rule) (rows cols : List Nat) : Prop :=
  ∃h : Mark F.m F.r F.c, (∀u∈rows, h.row<u) ∧ (∀v∈cols, v<h.col)

theorem every_pair {α : Type} (left right : Nat→α) (col : α→Nat) (xs : List Nat)
    (ordered : xs.Pairwise (·<·)) (label : ∀x∈xs, col (left x)=x ∧ col (right x)=x) (k : Nat)
    (enough : 2*k≤xs.length) :
    ∃ pairs : List (α×α), pairs.length=k ∧
      (∀z∈pairs, ∃x∈xs,∃y∈xs, x<y ∧ z=(left x,right y)) ∧
      pairs.Pairwise (fun a b=>col a.2<col b.1) := by
  induction k generalizing xs with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    cases xs with
    | nil => simp at enough
    | cons x rest =>
      cases rest with
      | nil => simp at enough; omega
      | cons y ys =>
        obtain ⟨xf,tail⟩ := List.pairwise_cons.mp ordered
        obtain ⟨yf,sort⟩ := List.pairwise_cons.mp tail
        have extend : ∀z∈ys,z∈x::y::ys := fun z hz=>by simp [hz]
        have lower : 2*k≤ys.length := by simp at enough; omega
        obtain ⟨ps,sz,wit,inc⟩ := ih ys sort (fun z hz=>label _ (extend _ hz)) lower
        have mx : x∈x::y::ys := by simp
        have my : y∈x::y::ys := by simp
        refine ⟨(left x,right y)::ps,by simp [sz],?_,List.pairwise_cons.mpr ⟨?_,inc⟩⟩
        · intro z hz; rcases List.mem_cons.mp hz with eq | hz
          · exact ⟨x,mx,y,my,xf y List.mem_cons_self,eq⟩
          · obtain ⟨a,ha,b,hb,lt,ez⟩ := wit z hz
            exact ⟨a,extend _ ha,b,extend _ hb,lt,ez⟩
        · intro z hz; obtain ⟨a,ha,b,_,_,rfl⟩ := wit z hz
          change col (right y)<col (left a)
          rw [(label y my).2,(label a (extend _ ha)).1]
          exact yf a ha

/-- Rich middle entries forbid every later larger entry of the child.
The old and future witnesses can use arbitrary rows within the side groups. -/
theorem rich_blocks {k : Nat} (F : Field k) (H A B : Mark F.m F.r F.c)
    (uAB : A.row<B.row) (vAB : A.col<B.col) (guardRow : H.row<A.row) (cap : B.col<H.col)
    (xs : List Nat) (ord : xs.Pairwise (·<·)) (size : 2*k≤xs.length)
    (below : ∀x∈xs, x<A.col)
    (support : ∀x∈xs, ∃l r : Mark F.m F.r F.c,
      l.col=x ∧ r.col=x ∧ H.row<l.row ∧ l.row<A.row ∧ B.row<r.row) : False := by
  classical
  let pick (x : Nat) := if hx : x∈xs then Classical.choose (support x hx) else A
  let later (x : Nat) := if hx : x∈xs then Classical.choose (Classical.choose_spec (support x hx)) else B
  have cert (x : Nat) (hx : x∈xs) :
      (pick x).col=x ∧ (later x).col=x ∧ H.row<(pick x).row ∧ (pick x).row<A.row ∧ B.row<(later x).row := by
    simpa [pick,later,hx] using Classical.choose_spec (Classical.choose_spec (support x hx))
  obtain ⟨ps,sz,witness,sep⟩ := every_pair pick later (fun x=>x.col) xs ord (fun x hx=>⟨(cert x hx).1,(cert x hx).2.1⟩) k size
  let pat : Pattern (fun z : Mark F.m F.r F.c=>z.row) (fun z=>z.col) := {
    guard := H, center := A, afterCenter := B, pairs := ps, first := guardRow, centerRows := uAB,
    capColumns := ⟨vAB,cap⟩, separated := sep,
    sideRows := by
      intro z hz; obtain ⟨x,hx,y,hy,_,rfl⟩ := witness z hz
      exact ⟨(cert x hx).2.2.1,(cert x hx).2.2.2.1,(cert y hy).2.2.2.2⟩
    sideColumns := by
      intro z hz; obtain ⟨x,hx,y,hy,lt,rfl⟩ := witness z hz
      simpa [(cert x hx).1,(cert y hy).2.1] using And.intro lt (below y hy) }
  exact F.excludes pat sz


def hits (rows cols : List Nat) (p : Nat→Nat→Bool) : Nat :=
  total rows (fun u=>(cols.filter (p u)).length)

private theorem hits_sum (rows cols : List Nat) (p : Nat→Nat→Bool) :
    hits rows cols p=total rows (fun u=>total cols (fun v=>bit (p u v=true))) :=
  sum_eq _ _ _ (fun u _=>count_filter cols (p u))

theorem hit_split (rows cols : List Nat) (p a b : Nat→Nat→Bool)
    (covers : ∀u∈rows, ∀v∈cols, p u v → a u v ∨ b u v) :
    hits rows cols p≤hits rows cols a+hits rows cols b := by
  rw [hits_sum,hits_sum,hits_sum,←sum_add]
  apply sum_le
  intro u hu; rw [←sum_add]
  apply sum_le
  intro v hv
  by_cases h : p u v
  · rcases covers u hu v hv h with ha | hb
    · simp [bit,h,ha]
    · simp [bit,h,hb]
  · simp [bit,h]

private theorem antichain (rows cols : List Nat) (ndR : rows.Nodup) (ndC : cols.Nodup)
    (p : Nat→Nat→Bool)
    (anti : ∀u∈rows, ∀z∈rows, u<z → ∀a∈cols, ∀b∈cols, a<b → p u a → ¬p z b) :
    hits rows cols p≤rows.length+cols.length := by
  let earlier := fun u v => cols.any (fun a=>decide (a<v) && p u a)
  let first := fun u v => p u v && !earlier u v
  let rest := fun u v => p u v && earlier u v
  have iff (u v : Nat) : earlier u v ↔ ∃a∈cols,a<v ∧ p u a := by simp [earlier,List.any_eq_true]
  have all := hit_split rows cols p first rest (by
    intro u _ v _ h
    by_cases old : earlier u v <;> simp [first,rest,old,h])
  have least (u x y : Nat) (hx : x∈cols) (lt : x<y) (hit : first u x) : ¬first u y := by
    have xh : p u x := (Bool.and_eq_true_iff.mp hit).1
    have yOld := (iff u y).2 ⟨x,hx,lt,xh⟩
    simp [first,yOld]
  have one (u : Nat) (_ : u∈rows) : (cols.filter (first u)).length≤1 := by
    rw [count_filter]
    apply unique_sum ndC
    intro x hx y hy px py
    rcases Nat.lt_trichotomy x y with lt | eq | gt
    · exact False.elim (least u x y hx lt px py)
    · exact eq
    · exact False.elim (least u y x hy gt py px)
  have single : hits rows cols first≤rows.length := by
    exact Nat.le_trans (sum_le rows _ (fun _=>1) one) (Nat.le_of_eq (by simp [sum_const]))
  have stop (u z v : Nat) (hu : u∈rows) (hz : z∈rows) (hv : v∈cols) (lt : u<z) (pu : rest u v) : ¬rest z v := by
    obtain ⟨_,yes⟩ := Bool.and_eq_true_iff.mp pu
    obtain ⟨a,ha,av,pa⟩ := (iff u v).1 yes
    have no := anti u hu z hz lt a ha v hv av pa
    intro hh; exact no (Bool.and_eq_true_iff.mp hh).1
  have many : hits rows cols rest≤cols.length := by
    apply singletons _ _ ndR
    intro v hv u hu z hz pu pz
    rcases Nat.lt_trichotomy u z with lt | eq | gt
    · exact False.elim (stop u z v hu hz hv lt pu pz)
    · exact eq
    · exact False.elim (stop z u v hz hu hv gt pz pu)
  omega

theorem prefix_count (xs ys : List Nat) (ord : xs.Pairwise (·<·))
    (i : Nat) (hi : i<xs.length) (p : Nat→Bool) (sub : ∀x∈xs,x∈ys ∧ p x) :
    i≤(ys.filter (fun a=>p a && decide (a<xs[i]))).length := by
  have nd : (xs.take i).Nodup := (List.take_sublist _ _).nodup (ord.imp Nat.ne_of_lt)
  have incl : xs.take i ⊆ ys.filter (fun a=>p a && decide (a<xs[i])) := by
    intro x hx
    obtain ⟨j,hj,ev⟩ := List.mem_iff_getElem.mp hx
    have jj : j<i := by simpa [Nat.min_eq_left (by omega : i≤xs.length)] using hj
    have inx := List.mem_of_mem_take hx
    obtain ⟨hy,px⟩ := sub _ inx
    have lower := ord.rel_getElem_of_lt (by omega : j<xs.length) hi jj
    have eq : xs[j]=x := by simpa using ev
    rw [eq] at lower
    exact List.mem_filter.mpr ⟨hy,by simp [px,lower]⟩
  have bound := nd.length_le_of_subset incl
  simpa [Nat.min_eq_left (by omega : i≤xs.length)] using bound

/-- In one child of the guarded partition, charge all columns that occur
again in any later child. The later witness can differ for every column. -/
theorem shared_cost {k : Nat} (F : Field k) (rows cols : List Nat)
    (ndR : rows.Nodup) (ordC : cols.Pairwise (·<·)) (guard : F.common rows cols)
    (future : ∀x∈cols, ∃z : Mark F.m F.r F.c, z.col=x ∧ ∀u∈rows,u<z.row) :
    F.count rows cols ≤ (2*k+1)*rows.length+2*cols.length := by
  obtain ⟨H,hrows,hcols⟩ := guard
  let old := fun u x=>rows.any (fun t=>decide (t<u) && F.m t x)
  have old_iff (u x : Nat) : old u x ↔ ∃t∈rows,t<u ∧ F.m t x := by simp [old,List.any_eq_true]
  let lower := fun u x=>cols.filter (fun a=>old u a && decide (a<x))
  let rich := fun u x=>decide (2*k≤(lower u x).length)
  let major := fun u x=>F.m u x && rich u x
  let minor := fun u x=>F.m u x && !rich u x
  have cover := hit_split rows cols F.m major minor (by intro u _ v _ h; cases a : rich u v <;> simp [a,h,major,minor])
  have firstCost : hits rows cols major≤rows.length+cols.length := by
    apply antichain _ _ ndR (ordC.imp Nat.ne_of_lt)
    intro u hu v hv uv a ha b hb ab ma mb
    obtain ⟨pA,ra⟩ := Bool.and_eq_true_iff.mp ma
    have pB := (Bool.and_eq_true_iff.mp mb).1
    let A := F.mark u a pA
    let B := F.mark v b pB
    apply F.rich_blocks H A B uv ab (hrows u hu) (hcols b hb) (lower u a)
      (List.Pairwise.filter _ ordC) (of_decide_eq_true ra)
    · intro x hx
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).2
    · intro x hx
      obtain ⟨used,inRange⟩ := List.mem_filter.mp hx
      obtain ⟨l,hl,lu,has⟩ := (old_iff u x).1 (Bool.and_eq_true_iff.mp inRange).1
      obtain ⟨q,eq,later⟩ := future x used
      exact ⟨F.mark l x has,q,rfl,eq,hrows l hl,lu,later v hv⟩
  let newHit := fun u x=>F.m u x && !old u x
  let repeated := fun u x=>old u x && !rich u x
  have pieces := hit_split rows cols minor newHit repeated (by
    intro u _ x _ m; obtain ⟨t,hm⟩ := Bool.and_eq_true_iff.mp m
    cases o : old u x <;> simp_all [newHit,repeated])
  have initial : hits rows cols newHit≤cols.length := by
    apply singletons _ _ ndR
    intro x _ u hu v hv t z
    have rule (a b : Nat) (ha : a∈rows) (ear : a<b) (oldH : newHit a x) : ¬newHit b x := by
      have oldB := (old_iff b x).2 ⟨a,ha,ear,(Bool.and_eq_true_iff.mp oldH).1⟩
      simp [newHit,oldB]
    rcases Nat.lt_trichotomy u v with lt | eq | gt
    · exact False.elim (rule u v hu lt t z)
    · exact eq
    · exact False.elim (rule v u hv gt z t)
  have limited (u : Nat) (_ : u∈rows) : (cols.filter (repeated u)).length≤2*k := by
    let xs := cols.filter (repeated u)
    apply Nat.le_of_not_gt
    intro long
    have hx : xs[2*k]∈xs := List.getElem_mem long
    have casesX (x : Nat) (mem : x∈xs) : x∈cols ∧ old u x ∧ ¬rich u x := by
      obtain ⟨h,a⟩ := List.mem_filter.mp mem
      have item := Bool.and_eq_true_iff.mp (show (old u x && !(rich u x))=true from a)
      exact ⟨h,item.1,by simpa using item.2⟩
    have low := prefix_count xs cols (List.Pairwise.filter _ ordC) (2*k) long (old u)
      (fun x h=>⟨(casesX x h).1,(casesX x h).2.1⟩)
    exact (casesX _ hx).2.2 (decide_eq_true low)
  have repCost : hits rows cols repeated≤(2*k)*rows.length :=
    Nat.le_trans (sum_le rows _ _ limited) (Nat.le_of_eq (sum_const _ _))
  change hits rows cols F.m≤_
  rw [Nat.add_mul,Nat.one_mul]
  omega


/-- The one shared-column fee used in both spatial recursions. -/
def Shared {k : Nat} (F : Field k rule) : Prop :=
  ∀ (rows cols : List Nat), rows.Nodup → cols.Pairwise (·<·) → F.common rows cols →
    (∀x∈cols, ∃z : Mark F.m F.r F.c, z.col=x ∧ ∀u∈rows,u<z.row) →
    F.count rows cols ≤ (2*k+1)*rows.length+2*cols.length

def part (rows : List Nat) (owner : Nat→Nat) (i : Nat) := rows.filter (fun u=>decide (owner u=i))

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

private theorem col_cover3 {k : Nat} (F : Field k rule) (rows cols : List Nat) (a b c : Nat→Bool)
    (covers : ∀u∈rows,∀v∈cols,F.m u v → a v ∨ b v ∨ c v) :
    F.count rows cols ≤ F.count rows (cols.filter a)+F.count rows (cols.filter b)+F.count rows (cols.filter c) := by
  have one := F.col_cover rows cols (fun v=>a v || b v) c (by
    intro u hu v hv hit; rcases covers u hu v hv hit with x | x | x <;> simp [x])
  have two := F.col_cover rows (cols.filter (fun v=>a v || b v)) a b (by
    intro _ _ v hv _; simpa using (List.mem_filter.mp hv).2)
  have eqA : (cols.filter (fun v=>a v || b v)).filter a=cols.filter a := by
    simp only [List.filter_filter]
    apply List.filter_congr; intro v _; cases a v <;> simp
  have eqB : (cols.filter (fun v=>a v || b v)).filter b=cols.filter b := by
    simp only [List.filter_filter]
    apply List.filter_congr; intro v _; cases b v <;> simp
  rw [eqA,eqB] at two; omega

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
def band (rows : List Nat) (base width : Nat) := ∀u∈rows, base≤u ∧ u<base+width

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

/-- A B-ary common-guard recursion of depth d costs at most its literal
row/column budget at each level. -/
theorem guarded_of_shared {k : Nat} (F : Field k rule) (shared : F.Shared) (B : Nat) (pos : 0<B) (d : Nat)
    (rows cols : List Nat) (nd : rows.Nodup) (sort : cols.Pairwise (·<·)) (base : Nat)
    (loc : band rows base (B^d)) (guard : F.common rows cols) :
    F.count rows cols≤(d+1)*charge (2*k+1) (2*B) rows cols := by
  induction d generalizing rows cols base with
  | zero =>
    have one := F.unit_cost rows cols nd base (by simpa using loc)
    have cover : cols.length≤2*B*cols.length := by
      have := Nat.mul_le_mul_right cols.length (show 1≤2*B by omega); simpa using this
    simp only [Nat.zero_add,Nat.one_mul,charge]; omega
  | succ d ih =>
    let w := B^d
    let owner := groupNo base w
    have pw : 0<w := Nat.pow_pos pos
    have span : band rows base (B*w) := by simpa [w,Nat.pow_succ,Nat.mul_comm] using loc
    let row := part rows owner
    let col := fun i=>cols.filter (F.finalCol rows owner i)
    let share := fun i=>cols.filter (F.forward rows owner i)
    have inside (u : Nat) (hu : u∈rows) : owner u<B := (in_group span pw hu).1
    have rsum := partition_len rows owner B inside
    have csum : total (List.range B) (fun i=>(col i).length)≤cols.length :=
      singletons _ _ List.nodup_range _ (fun _ _ _ _ _ _ a b=>F.unique_final rows owner a b)
    have pay (i : Nat) :
        F.count (row i) (share i)≤charge (2*k+1) 2 (row i) (share i) := by
      obtain ⟨H,early,high⟩ := guard
      apply shared _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort)
        ⟨H,fun u hu=>early _ (part_iff.mp hu).1,fun x hx=>high _ (List.mem_filter.mp hx).1⟩
      intro x hx
      obtain ⟨v,hv,later,hit⟩ := forward_iff.mp (List.mem_filter.mp hx).2
      refine ⟨F.mark v x hit,rfl,?_⟩
      intro u hu
      obtain ⟨ru,iu⟩ := part_iff.mp hu
      apply group_order span pw ru hv
      change owner u<owner v
      rw [iu]; exact later
    have keep (i : Nat) :
        F.count (row i) (col i)≤(d+1)*charge (2*k+1) (2*B) (row i) (col i) := by
      obtain ⟨H,early,high⟩ := guard
      exact ih _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort) (base+i*w)
        (next_band span pw i) ⟨H,fun _ hu=>early _ (part_iff.mp hu).1,
          fun _ hx=>high _ (List.mem_filter.mp hx).1⟩
    have each (i : Nat) (_ : i∈List.range B) :
        F.count (row i) cols≤charge (2*k+1) 2 (row i) (share i)+(d+1)*charge (2*k+1) (2*B) (row i) (col i) := by
      have spl := F.col_cover (row i) cols (F.forward rows owner i) (F.finalCol rows owner i) (by
        intro u hu x _ hit
        obtain ⟨inR,same⟩ := part_iff.mp hu
        have seen := occurs_iff.mpr ⟨u,inR,same,hit⟩
        by_cases adv : F.forward rows owner i x <;> simp [finalCol,seen,adv])
      exact Nat.le_trans spl (Nat.add_le_add (pay i) (keep i))
    have whole := sum_le (List.range B) _ _ each
    rw [sum_add,sum_mul] at whole
    have partitions := partition_total rows owner B inside (fun u=>(cols.filter (F.m u)).length)
    change total (List.range B) (fun i=>F.count (row i) cols)=F.count rows cols at partitions
    rw [partitions] at whole
    have sh := split_charge B (2*k+1) 2 row share rows.length (B*cols.length)
      (Nat.le_of_eq rsum) (col_budget B cols _)
    have rest := split_charge B (2*k+1) (2*B) row col rows.length cols.length (Nat.le_of_eq rsum) csum
    have paid := Nat.le_trans whole (Nat.add_le_add sh (Nat.mul_le_mul_left (d+1) rest))
    have repr : (2*k+1)*rows.length+2*(B*cols.length)=charge (2*k+1) (2*B) rows cols := by
      simp only [charge,Nat.mul_assoc]
    change F.count rows cols≤(2*k+1)*rows.length+2*(B*cols.length)+(d+1)*charge (2*k+1) (2*B) rows cols at paid
    rw [repr] at paid
    rw [Nat.succ_mul]
    omega


private def beforeCols {k : Nat} (F : Field k rule) (rows cols : List Nat) (owner : Nat→Nat) (i : Nat) :=
  cols.filter (fun v=>rows.any (fun u=>decide (owner u<i) && F.m u v))

private theorem before_iff {k : Nat} {F : Field k rule} {rows cols : List Nat} {owner : Nat→Nat} {i v : Nat} :
    v∈F.beforeCols rows cols owner i ↔ v∈cols ∧ ∃u∈rows,owner u<i ∧ F.m u v := by
  simp [beforeCols,List.any_eq_true]

private def below (xs : List Nat) (v : Nat) := xs.any (fun x=>decide (v<x))

private theorem below_iff {xs : List Nat} {v : Nat} : below xs v ↔ ∃x∈xs,v<x := by
  simp [below,List.any_eq_true]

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

private theorem one_column {k : Nat} (F : Field k rule) (rows cols : List Nat) (few : cols.length≤1) :
    F.count rows cols≤rows.length := by
  have low := sum_le rows (fun u=>(cols.filter (F.m u)).length) (fun _=>1)
    (fun _ _=>Nat.le_trans (List.length_filter_le _ _) few)
  simpa [sum_const,count] using low

/-- The unrestricted recursion splits only the rows. In child i all columns
below the largest past occupied column share a common guard. The maximum
itself costs one entry per row, and the strictly higher surviving column
sets are pairwise disjoint across the children. -/
theorem unrestricted_of_shared {k : Nat} (F : Field k rule) (shared : F.Shared) (B : Nat) (pos : 0<B) (d : Nat)
    (rows cols : List Nat) (nd : rows.Nodup) (sort : cols.Pairwise (·<·)) (base : Nat)
    (loc : band rows base (B^d)) :
    F.count rows cols≤(d+1)^2*charge (2*k+2) (2*B*B) rows cols := by
  induction d generalizing rows cols base with
  | zero =>
    have one := F.unit_cost rows cols nd base (by simpa using loc)
    have cover : cols.length≤2*B*B*cols.length := by
      have := Nat.mul_le_mul_right cols.length (show 1≤2*B*B from Nat.mul_pos (by omega) pos); simpa using this
    simp only [Nat.zero_add,Nat.one_pow,Nat.one_mul,charge]; omega
  | succ d ih =>
    let w := B^d
    let owner := groupNo base w
    have pw : 0<w := Nat.pow_pos pos
    have span : band rows base (B*w) := by simpa [w,Nat.pow_succ,Nat.mul_comm] using loc
    let row := part rows owner
    let past := F.beforeCols rows cols owner
    let low := fun i=>below (past i)
    let mid := fun i v=>decide (v∈past i) && !low i v
    let tail := fun i v=>F.occurs rows owner i v && !low i v && decide (v∉past i)
    let col := fun i=>cols.filter (tail i)
    have inside (u : Nat) (hu : u∈rows) : owner u<B := (in_group span pw hu).1
    have rsum := partition_len rows owner B inside
    have csum : total (List.range B) (fun i=>(col i).length)≤cols.length := by
      apply singletons _ _ List.nodup_range
      intro v hv i _ j _ ci cj
      have impossible {a b : Nat} (lt : a<b) (ca : tail a v) (cb : tail b v) : False := by
        obtain ⟨u,hu,eq,cell⟩ := occurs_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ca).1).1
        have before : v∈past b := before_iff.mpr ⟨hv,u,hu,eq ▸ lt,cell⟩
        simp [tail,before] at cb
      rcases Nat.lt_trichotomy i j with lt | eq | gt
      · exact False.elim (impossible lt ci cj)
      · exact eq
      · exact False.elim (impossible gt cj ci)
    have lowCost (i : Nat) :
        F.count (row i) (cols.filter (low i))≤(d+1)*charge (2*k+1) (2*B) (row i) (cols.filter (low i)) := by
      by_cases trivial : past i=[]
      · have emp : cols.filter (low i)=[] := by simp [low,below,trivial]
        simp [emp,count_empty]
      · obtain ⟨v,hv,top⟩ := maximum (past i) trivial
        obtain ⟨_,u,hu,early,hit⟩ := before_iff.mp hv
        apply F.guarded_of_shared shared B pos d _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort) (base+i*w)
          (next_band span pw i)
        refine ⟨F.mark u v hit,?_,?_⟩
        · intro z hz
          obtain ⟨rz,iz⟩ := part_iff.mp hz
          apply group_order span pw hu rz
          change owner z=i at iz
          change owner u<owner z; rw [iz]; exact early
        · intro x hx; obtain ⟨g,hg,xg⟩ := below_iff.mp (List.mem_filter.mp hx).2
          exact Nat.lt_of_lt_of_le xg (top _ hg)
    have midCost (i : Nat) : F.count (row i) (cols.filter (mid i))≤(row i).length := by
      apply F.one_column; rw [count_filter]
      apply unique_sum (sort.imp Nat.ne_of_lt)
      intro x _ y _ px py
      have not_lt {a b : Nat} (lt : a<b) (ca : mid i a) (cb : mid i b) : False := by
        have hb : b∈past i := of_decide_eq_true (Bool.and_eq_true_iff.mp cb).1
        have yes : low i a := below_iff.mpr ⟨b,hb,lt⟩
        simp [mid,yes] at ca
      rcases Nat.lt_trichotomy x y with lt | eq | gt
      · exact False.elim (not_lt lt px py)
      · exact eq
      · exact False.elim (not_lt gt py px)
    have keep (i : Nat) :
        F.count (row i) (col i)≤(d+1)^2*charge (2*k+2) (2*B*B) (row i) (col i) :=
      ih _ _ (List.filter_sublist.nodup nd) (List.Pairwise.filter _ sort) (base+i*w) (next_band span pw i)
    have each (i : Nat) (_ : i∈List.range B) :
        F.count (row i) cols ≤ (d+1)*charge (2*k+1) (2*B) (row i) (cols.filter (low i)) +
          (row i).length +(d+1)^2*charge (2*k+2) (2*B*B) (row i) (col i) := by
      have split := F.col_cover3 (row i) cols (low i) (mid i) (tail i) (by
        intro u hu v _ hit
        obtain ⟨current,same⟩ := part_iff.mp hu
        have seen := occurs_iff.mpr ⟨u,current,same,hit⟩
        by_cases lo : low i v <;> by_cases old : v∈past i <;> simp [mid,tail,lo,old,seen])
      exact Nat.le_trans split (Nat.add_le_add (Nat.add_le_add (lowCost i) (midCost i)) (keep i))
    have whole := sum_le (List.range B) _ _ each
    rw [sum_add,sum_add,sum_mul,sum_mul] at whole
    have partitions := partition_total rows owner B inside (fun u=>(cols.filter (F.m u)).length)
    change total (List.range B) (fun i=>F.count (row i) cols)=F.count rows cols at partitions
    rw [partitions,rsum] at whole
    let A := charge (2*k+2) (2*B*B) rows cols
    have paid := split_charge B (2*k+1) (2*B) row (fun i=>cols.filter (low i)) rows.length (B*cols.length)
      (Nat.le_of_eq rsum) (col_budget B cols low)
    have short : (2*k+1)*rows.length+(2*B)*(B*cols.length)≤A := by
      dsimp [A,charge]
      rw [←Nat.mul_assoc (2*B) B]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    have rs : rows.length≤A := by
      have bound := Nat.mul_le_mul_right rows.length (by omega : 1≤2*k+2)
      simp only [Nat.one_mul] at bound
      dsimp [A,charge]; omega
    have rest := split_charge B (2*k+2) (2*B*B) row col rows.length cols.length (Nat.le_of_eq rsum) csum
    have all := Nat.le_trans whole (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (d+1) (Nat.le_trans paid short)) rs)
      (Nat.mul_le_mul_left ((d+1)^2) rest))
    change F.count rows cols≤(d+1)*A+A+(d+1)^2*A at all
    change F.count rows cols≤(d+2)^2*A
    have growth : (d+1)+1+(d+1)^2≤(d+2)^2 := by
      have e : (d+2)^2=(d+1)^2+(d+1)+(d+1)+1 := by
        change ((d+1)+1)^2=(d+1)^2+(d+1)+(d+1)+1
        generalize d+1=x
        change (x+1)^2=x^2+x+x+1
        simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ]; omega
      omega
    have more := Nat.mul_le_mul_right A growth
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at more
    exact Nat.le_trans all more


theorem guarded_depth {k : Nat} (F : Field k) (B : Nat) (pos : 0<B) (d : Nat)
    (rows cols : List Nat) (nd : rows.Nodup) (sort : cols.Pairwise (·<·)) (base : Nat)
    (loc : band rows base (B^d)) (guard : F.common rows cols) :
    F.count rows cols≤(d+1)*charge (2*k+1) (2*B) rows cols :=
  F.guarded_of_shared F.shared_cost B pos d rows cols nd sort base loc guard

theorem unrestricted_depth {k : Nat} (F : Field k) (B : Nat) (pos : 0<B) (d : Nat)
    (rows cols : List Nat) (nd : rows.Nodup) (sort : cols.Pairwise (·<·)) (base : Nat)
    (loc : band rows base (B^d)) :
    F.count rows cols≤(d+1)^2*charge (2*k+2) (2*B*B) rows cols :=
  F.unrestricted_of_shared F.shared_cost B pos d rows cols nd sort base loc

end Field
private def bounded (m : Matrix) (r c : Nat) : Matrix := fun i j=>decide (i<r ∧ j<c) && m i j

private def toField {k : Nat} (m : Matrix) (r c : Nat) (h : Avoids k m r c) : Field k where
  m := bounded m r c
  r := r
  c := c
  valid := fun _ _ p=>of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
  excludes := by
    let f : Mark (bounded m r c) r c→Mark m r c := fun z=>
      ⟨z.row,z.col,z.rowBound,z.colBound,(Bool.and_eq_true_iff.mp z.hit).2⟩
    exact reflects h f (fun _ _ lt=>lt) (fun _ _ lt=>lt)

private theorem toField_mass {k : Nat} (m : Matrix) (r c : Nat) (h : Avoids k m r c) :
    (toField m r c h).count (List.range r) (List.range c)=mass m r c := by
  unfold Field.count
  have scope (i : Nat) (hi : i∈List.range r) :
      ((List.range c).filter ((toField m r c h).m i)).length=rowSum m i c := by
    rw [count_filter]
    unfold total rowSum
    rw [range_sum]
    apply sum_eq_on
    intro b hb
    simp [toField,bounded,bit,List.mem_range.mp hi,hb]
  rw [sum_eq _ _ _ scope]
  exact range_sum _ _

theorem finite_field {rule : Rule} {k : Nat} (F : Field k rule) (shared : F.Shared)
    (B d : Nat) (kpos : 0<k) (Bpos : 0<B) (size : F.r≤B^d) :
    F.count (List.range F.r) (List.range F.c) ≤ 4*(d+1)^2*(k*F.r+(B*B)*F.c) := by
  have rect := F.unrestricted_of_shared shared B Bpos d (List.range F.r) (List.range F.c) List.nodup_range
    List.pairwise_lt_range 0 (by intro u hu; simp only [Nat.zero_add]; exact ⟨by omega,Nat.lt_of_lt_of_le (List.mem_range.mp hu) size⟩)
  simp only [Field.charge,List.length_range] at rect
  have rr := Nat.mul_le_mul_right F.r (by omega : 2*k+2≤4*k)
  have cc := Nat.mul_le_mul_right F.c (Nat.mul_le_mul_right (B*B) (by decide : 2≤4))
  have sides : (2*k+2)*F.r+2*B*B*F.c≤4*(k*F.r+(B*B)*F.c) := by
    rw [Nat.mul_add]
    simpa only [Nat.mul_assoc] using Nat.add_le_add rr cc
  have fee := Nat.le_trans rect (Nat.mul_le_mul_left ((d+1)^2) sides)
  exact Nat.le_trans fee (Nat.le_of_eq (by ac_rfl))

/-- Absolute finite estimate at a given arity and depth. The column count
has no size restriction, even when far larger than B^d. -/
theorem finite_rect (k B d r c : Nat) (kpos : 0<k) (Bpos : 0<B) (size : r≤B^d)
    (m : Matrix) (h : Avoids k m r c) :
    mass m r c≤4*(d+1)^2*(k*r+(B*B)*c) := by
  let F := toField m r c h
  rw [←toField_mass m r c h]
  exact finite_field F F.shared_cost B d kpos Bpos size

def arity (k : Nat) := 2^(max 1 (k.log2/8))

theorem arity_lower (k : Nat) : 2≤arity k := by
  change 2^1≤2^(max 1 (k.log2/8))
  exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_left _ _)

private theorem order_bound (k : Nat) : k≤(arity k)^16 := by
  have q := Nat.lt_log2_self (n:=k)
  have lead : k.log2+1 ≤ max 1 (k.log2/8) *16 := by
    have a := Nat.le_max_left 1 (k.log2/8)
    have b := Nat.le_max_right 1 (k.log2/8)
    omega
  have power := Nat.pow_le_pow_right (by decide : 0<2) lead
  rw [Nat.pow_mul] at power
  exact Nat.le_trans (Nat.le_of_lt q) power

theorem square_arity (k : Nat) (kp : 0<k) :
    (arity k*arity k)*(arity k*arity k)≤16*k := by
  unfold arity
  by_cases small : k.log2/8≤1
  · rw [Nat.max_eq_left small]
    change 16≤16*k
    simpa using Nat.mul_le_mul_left 16 kp
  · rw [Nat.max_eq_right (by omega : 1≤k.log2/8)]
    have enough := (Nat.le_log2 (by omega : k≠0)).1 (by omega : k.log2/8*4≤k.log2)
    rw [Nat.pow_mul] at enough
    have four (z : Nat) : (z*z)*(z*z)=z^4 := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
    rw [four]
    exact Nat.le_trans enough (by omega)

def H : Nat := 16384

theorem sized (k : Nat) :
    stripSize H k (arity k*arity k)≤(arity k)^50 ∧ sampleSize H (arity k*arity k)≤(arity k)^50 := by
  let B := arity k
  have coef : 2*((2*H+1)*(2*H+1))≤B^32 := by
    exact Nat.le_trans (by decide : 2*((2*H+1)*(2*H+1))≤2^32) (Nat.pow_le_pow_left (arity_lower k) 32)
  have bb : B*B=B^2 := (Nat.pow_two _).symm
  have mass : (B*B)*k≤B^18 := by
    have ext := Nat.mul_le_mul_left (B*B) (order_bound k)
    rw [bb] at ext
    change B^2*k≤B^2*B^16 at ext
    rw [←Nat.pow_add] at ext
    simpa [bb] using ext
  have mass2 : (B*B)*(B*B)≤B^18 := by
    rw [bb,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by have := arity_lower k; dsimp [B]; omega) (by decide)
  have expand (a b : Nat) : 2*(tall H a*tall H b)=(2*((2*H+1)*(2*H+1)))*(a*b) := by
    unfold tall; ac_rfl
  change 2*(tall H (B*B)*tall H k)≤B^50 ∧ 2*(tall H (B*B)*tall H (B*B))≤B^50
  rw [expand,expand]
  constructor
  · exact Nat.le_trans (Nat.mul_le_mul coef mass) (Nat.le_of_eq (Nat.pow_add B 32 18).symm)
  · exact Nat.le_trans (Nat.mul_le_mul coef mass2) (Nat.le_of_eq (Nat.pow_add B 32 18).symm)

theorem strip_bounds (k : Nat) (kp : 0<k) :
    let g:=arity k*arity k
    (∀n≤sampleSize H k,∀m, Avoids k m (stripSize H k g) n →
      mass m (stripSize H k g) n≤H*(k*stripSize H k g+g*n)) ∧
    (∀n≤sampleSize H g,∀m, Avoids k m n (stripSize H k g) →
      mass m n (stripSize H k g)≤H*(k*n+g*stripSize H k g)) := by
  dsimp only
  have row (r c : Nat) (cap : r≤(arity k)^50) (m : Matrix) (ok : Avoids k m r c) :
      mass m r c≤H*(k*r+(arity k*arity k)*c) :=
    Nat.le_trans (finite_rect k (arity k) 50 r c kp (Nat.lt_of_lt_of_le (by decide) (arity_lower k)) cap m ok)
      (Nat.mul_le_mul_right _ (by decide : 4*(50+1)^2≤H))
  exact ⟨fun n _ m ok=>row _ n (sized k).1 m ok,
    fun n cap m ok=>row n _ (Nat.le_trans cap (sized k).2) m ok⟩

/-- The square oscillator estimate has one absolute coefficient uniform
over all dimensions and every positive threshold. -/
theorem square (k : Nat) (pos : 0<k) (n : Nat) (m : Matrix) (ok : Avoids k m n n) :
    mass m n n≤(4*H*(1+(2*H+1)*16))*(k*n) := by
  let g := arity k*arity k
  let F := family k
  have rows (c : Nat) (hc : c≤sampleSize H k) :=
    (strip_bounds k pos).1 c hc _ (largest_avoids k (stripSize H k g) c)
  have cols (r : Nat) (hr : r≤sampleSize H g) :=
    (strip_bounds k pos).2 r hr _ (largest_avoids k r (stripSize H k g))
  have a := arity_lower k
  have bg : 0<g := Nat.mul_pos (by omega) (by omega)
  have estimate := extremal_bootstrap F H k g pos bg rows cols n n
  have paid := Nat.le_trans (extremal_upper k n n m ok) estimate
  have price := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (2*H+1) (square_arity k pos))
  have goal := Nat.le_trans paid (Nat.mul_le_mul_left (4*H) (Nat.add_le_add_left price (k*n)))
  have expand : (1+(2*H+1)*16)*(k*n)=k*n+((2*H+1)*(16*k))*n := by
    rw [Nat.add_mul 1,Nat.one_mul]; ac_rfl
  rw [Nat.mul_assoc (4*H) (1+(2*H+1)*16) (k*n),expand]
  exact goal

end DequeOscFinite
