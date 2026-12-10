import Geometry.TraversalTree

/-! Preorder date normalization for arbitrary signed inherited profiles and real
per-ray ceilings. The relabeling is local to each ancestor chain. -/
namespace DequeSplit.Tree
open DequeHeights

private def nextCode (s t : Int) (f : Int → Int) (x : Int) : Int :=
  if s ≤ x then t else min (t-1) (f x)

private theorem code_old {s t x : Int} {f : Int → Int} (xs : x<s) (xt : f x<t) :
    nextCode s t f x=f x := by simp [nextCode,show ¬s≤x by omega,Int.min_eq_right (by omega : f x≤t-1)]

private theorem code_new (s t : Int) (f : Int→Int) : nextCode s t f s=t := by simp [nextCode]

private def Law (f : Int→Int) (xs : List Int) := ∀v∈xs,∀b, b<v ↔ f b<f v

private theorem scan_code (s t b B : Int) (f : Int→Int) (xs : List Int)
    (truth : ∀v∈xs,b<v ↔ B<f v) (law : Law f xs)
    (early : ∀v∈xs,v<s ∧ f v<t) :
    scanFrom t B (xs.map f) = (scanFrom s b xs).map (nextCode s t f) := by
  induction xs generalizing b B with
  | nil => rfl
  | cons x xs ih =>
    have lx : x<s ∧ f x<t := early x (by simp)
    have mark := truth x (by simp)
    have tail : Law f xs := fun v hv=>law v (by simp [hv])
    have prior : ∀v∈xs,v<s ∧ f v<t := fun v hv=>early v (by simp [hv])
    by_cases hit : b<x
    · simp only [List.map_cons,scanFrom,hit,mark.mp hit,ite_true,code_new]
      exact congrArg (List.cons t) (ih x (f x) (fun v hv=>law v (by simp [hv]) x) tail prior)
    · have non : ¬B<f x := fun p=>hit (mark.mpr p)
      simp only [List.map_cons,scanFrom,hit,non,ite_false,code_old lx.1 lx.2]
      exact congrArg (List.cons (f x)) (ih b B (fun v hv=>truth v (by simp [hv])) tail prior)

private theorem gen_congr (T : Tree) {C D : Ceilings} (xs : List Int) (b : Nat)
    (agree : ∀k,b≤k → k<b+T.size → C.left k=D.left k ∧ C.right k=D.right k) :
    T.genRows C xs b=T.genRows D xs b := by
  induction T generalizing xs b with
  | nil => rfl
  | node l s d r ih jh =>
    have localEq := agree (b+l.size) (by omega) (by simp [size]; omega)
    simp only [genRows,localEq.1,localEq.2]
    congr 2
    · exact ih _ _ (fun k a v=>agree k a (by simp [size]; omega))
    · exact jh _ _ (fun k a v=>agree k (by omega) (by simp [size]; omega))

private def join (a : Nat) (L R : Ceilings) (cl cr : Int) : Ceilings :=
  ⟨fun k=>if k<a then L.left k else if a<k then R.left k else cl,
   fun k=>if k<a then L.right k else if a<k then R.right k else cr⟩

private theorem parts (xs : List Int) (a b : Nat) (dim : xs.length=a+1+b) :
    ∃ L x R,xs=L++x::R ∧ L.length=a ∧ R.length=b := by
  have lt : a<xs.length := by omega
  have nl : (xs.take a).length=a := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  have whole := List.take_append_drop a xs
  cases hd : xs.drop a with
  | nil => have h := congrArg List.length hd; simp at h; omega
  | cons x R =>
    rw [hd] at whole
    have n := congrArg List.length whole
    simp [nl] at n
    exact ⟨xs.take a,x,R,whole.symm,nl,by omega⟩

private theorem after_law {s t : Int} {f : Int→Int} {xs : List Int}
    (law : Law f xs) (early : ∀v∈xs,v<s ∧ f v<t) (ys : List Int)
    (fromOld : ∀v∈ys,v=s ∨ v∈xs) : Law (nextCode s t f) ys := by
  intro v hv b
  rcases fromOld v hv with rfl|mem
  · by_cases le : v≤b <;> simp [nextCode,le] <;> omega
  · have h := early v mem
    rw [code_old h.1 h.2]
    have eq := law v mem b
    by_cases le : s≤b <;> simp [nextCode,le] <;> omega

private theorem marks_code (s t : Int) (f : Int→Int) (ys : List Int) (b : Nat)
    (safe : ∀v∈ys,v=s ∨ (v<s ∧ f v<t)) :
    marks t b (ys.map (nextCode s t f))=marks s b ys := by
  induction ys generalizing b with
  | nil => rfl
  | cons y ys ih =>
    have tail := ih (b+1) (fun v hv=>safe v (by simp [hv]))
    rcases safe y (by simp) with rfl|⟨less,old⟩
    · simp [marks,code_new,tail]
    · simp [marks,code_old less old,show f y≠t by omega,show y≠s by omega,tail]

private theorem reindex_core (T : Tree) (C : Ceilings) (xs : List Int) (b : Nat) (t : Int) (f : Int→Int)
    (dim : xs.length=T.size) (ord : T.ordered) (fresh : T.Fresh xs)
    (law : Law f xs) (early : ∀v∈xs,f v<t) :
    ∃ D : Ceilings,(T.label t).genRows D (xs.map f) b=T.genRows C xs b := by
  induction T generalizing xs b t f with
  | nil => exact ⟨C,rfl⟩
  | node l s dir r ih jh =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := parts xs l.size r.size dim
    have low := fresh s (by simp [times])
    have allLow : ∀ v∈(L++x::R), v<s ∧ f v<t := fun v hv=>⟨low v hv, early v hv⟩
    let p := b+l.size
    let ls := scanBack s (min (C.left p) x) L
    let rs := scanFrom s (min (C.right p) x) R
    have fromL : ∀v∈ls,v=s ∨ v∈L := by
      intro v hv
      have a := scan_mem s (min (C.left p) x) L.reverse (List.mem_reverse.mp hv)
      simpa using a
    have fromR : ∀v∈rs,v=s ∨ v∈R := fun _ hv=>scan_mem _ _ _ hv
    have lA : ∀v∈ls,v=s ∨ v∈(L++x::R) := by intro v hv; simpa only [List.mem_append] using (fromL v hv).imp_right (fun a=>Or.inl a)
    have rA : ∀v∈rs,v=s ∨ v∈(L++x::R) := by intro v hv; exact (fromR v hv).imp_right (fun a=>by simp [a])
    have encodedL : scanBack t (min (f (C.left p)) (f x)) (L.map f) = ls.map (nextCode s t f) := by
      have member : ∀v∈L.reverse,v∈L++x::R := fun _ h=>by simp [List.mem_reverse.mp h]
      have e := scan_code s t (min (C.left p) x) (min (f (C.left p)) (f x)) f L.reverse
        (fun v hv=>by have e := law v (member v hv) (C.left p); have e' := law v (member v hv) x; omega)
        (fun v hv=>law v (member v hv)) (fun v hv=>allLow v (member v hv))
      simpa [scanBack,ls,List.map_reverse] using congrArg List.reverse e
    have encodedR : scanFrom t (min (f (C.right p)) (f x)) (R.map f) = rs.map (nextCode s t f) := by
      have member : ∀v∈R,v∈L++x::R := fun _ h=>by simp [h]
      exact scan_code s t (min (C.right p) x) (min (f (C.right p)) (f x)) f R
        (fun v hv=>by have e := law v (member v hv) (C.right p); have e' := law v (member v hv) x; omega)
        (fun v hv=>law v (member v hv)) (fun v hv=>allLow v (member v hv))
    have freshL : l.Fresh ls := by
      intro u hu v hv
      have h := ord.1 u (List.mem_append_left _ hu)
      rcases lA v hv with rfl|m
      · exact h
      · exact Int.lt_trans (low v m) h
    have freshR : r.Fresh rs := by
      intro u hu v hv
      have h := ord.1 u (List.mem_append_right _ hu)
      rcases rA v hv with rfl|m
      · exact h
      · exact Int.lt_trans (low v m) h
    have before : ∀v, nextCode s t f v≤t := by intro v; by_cases h : s≤v <;> simp [nextCode,h] <;> omega
    obtain ⟨DL,okL⟩ := ih ls b (t+1) (nextCode s t f) (by simp [ls,scanBack,nl])
      ord.2.1 freshL (after_law law allLow ls lA) (fun v _=>by have := before v; omega)
    obtain ⟨DR,okR⟩ := jh rs (p+1) (t+1+l.size) (nextCode s t f) (by simp [rs,nr])
      ord.2.2 freshR (after_law law allLow rs rA) (fun v _=>by have := before v; omega)
    let D := join p DL DR (f (C.left p)) (f (C.right p))
    have useL := gen_congr (l.label (t+1)) (C:=D) (D:=DL) (ls.map (nextCode s t f)) b
      (fun k _ h=>by simp only [label_size] at h; simp [D,join,p,h])
    have useR := gen_congr (r.label (t+1+l.size)) (C:=D) (D:=DR) (rs.map (nextCode s t f)) (p+1)
      (fun k h _=>by
        have more : p<k := by omega
        have back : ¬k<p := by omega
        simp [D,join,more,back])
    have root := marks_code s t f (ls++s::rs) b (by
      intro v hv; simp only [List.mem_append,List.mem_cons] at hv
      rcases hv with a|eq|a
      · exact (lA v a).imp_right (allLow v)
      · exact Or.inl eq
      · exact (rA v a).imp_right (allLow v))
    refine ⟨D,?_⟩
    simp only [List.map_append,List.map_cons,label]
    rw [genRows_split _ _ _ _ D _ _ _ b (by simp [nl]), genRows_split _ _ _ _ C _ _ _ b nl]
    simp only [label_size,show b+l.size=p from rfl]
    rw [show D.left p=f (C.left p) by simp [D,join],show D.right p=f (C.right p) by simp [D,join],encodedL,encodedR,useL,useR,okL,okR]
    exact congrArg (fun row=>row :: (l.genRows C ls b++r.genRows C rs (p+1))) (by simpa only [List.map_append,List.map_cons,code_new] using root)

/-- Representing the physical stamps by their chronology along their ancestor path
leaves *every* touched global rank on every true split unchanged. -/
theorem reindex (T : Tree) (C : Ceilings) (xs : List Int) (dim : xs.length=T.size)
    (ordered : T.ordered) (fresh : T.Fresh xs) : ∃D : Ceilings, ∃ys : List Int,
    ys.length=T.size ∧ (∀x∈ys,x≤0) ∧ (T.label 1).genRows D ys 0=T.genRows C xs 0 := by
  let M := xs.foldl max 0
  have bound : ∀x∈xs,x≤M := by
    have aux : ∀(a : List Int) (b : Int), b≤a.foldl max b ∧ ∀x∈a,x≤a.foldl max b := by
      intro a; induction a with
      | nil => simp
      | cons x xs ih =>
        intro b
        have h:=ih (max b x)
        simp only [List.foldl_cons,List.mem_cons,forall_eq_or_imp]
        exact ⟨by omega,by omega,h.2⟩
    exact (aux xs 0).2
  let f := fun x:Int=>x-M
  obtain ⟨D,out⟩ := reindex_core T C xs 0 1 f dim ordered fresh (fun v _ b=>by simp [f])
    (fun v hv=>by have := bound v hv; dsimp [f]; omega)
  exact ⟨D,xs.map f,by simpa using dim,by simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]; intro y hy; dsimp [f]; have := bound y hy; omega,out⟩

end DequeSplit.Tree
