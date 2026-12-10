import Std

/-! Finite error and multiplicity accounting for partially defined injective
moves on a fixed list. Numerical port labels may be repeated arbitrarily. -/

namespace DequePartial

def missing (xs : List α) (f : α→Option β) := xs.filter (fun x => (f x).isNone)

def walk (f : α→Option α) : Nat→α→Option α
  | 0,x => some x
  | n+1,x => (f x).bind (walk f n)

structure On (xs : List α) (f : α→Option α) : Prop where
  closed : ∀ x∈xs, ∀y, f x=some y → y∈xs
  injective : ∀ x∈xs, ∀ x'∈xs, ∀y, f x=some y → f x'=some y → x=x'

theorem inject_count (xs : List α) (ys : List β) (f : α→β) (nd : xs.Nodup)
    (inside : ∀x∈xs, f x∈ys) (inj : ∀x∈xs, ∀y∈xs, f x=f y → x=y) : xs.length≤ys.length := by
  have distinct : (xs.map f).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun ha hb ne eq => ne (inj _ ha _ hb eq)))
  have sub : xs.map f ⊆ ys := by
    intro a ha; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha; exact inside _ hx
  simpa using distinct.length_le_of_subset sub

private def tag (f : α→Option α) (x : α) : Sum α α :=
  match f x with | none=>.inl x | some y=>.inr y

theorem bind_missing (xs : List α) (nd : xs.Nodup) {f : α→Option α} (D : On xs f) (g : α→Option β) :
    (missing xs (fun x => (f x).bind g)).length≤ (missing xs f).length+(missing xs g).length := by
  let bad := missing xs (fun x => (f x).bind g)
  let labels : List (Sum α α) := (missing xs f).map .inl ++ (missing xs g).map .inr
  have bound : bad.length≤labels.length := by
    apply inject_count _ _ (tag f) (nd.filter _)
    · intro x hx
      obtain ⟨inside,failed⟩ := List.mem_filter.mp hx
      cases h : f x with
      | none =>
        have first : x∈missing xs f := List.mem_filter.mpr ⟨inside,by simp [h]⟩
        simpa only [tag,h] using List.mem_append_left _ (List.mem_map_of_mem (f:=Sum.inl) first)
      | some y =>
        have after : (g y).isNone := by simpa [h] using failed
        have dest : y∈missing xs g := List.mem_filter.mpr ⟨D.closed _ inside _ h,after⟩
        simpa only [tag,h] using List.mem_append_right _ (List.mem_map_of_mem (f:=Sum.inr) dest)
    · intro x hx y hy eq
      cases h : f x <;> cases h' : f y <;> simp [tag,h,h'] at eq
      · exact eq
      · subst_vars
        exact D.injective _ (List.mem_filter.mp hx).1 _ (List.mem_filter.mp hy).1 _ h h'
  simpa [labels] using bound

theorem walk_missing (xs : List α) (nd : xs.Nodup) (f : α→Option α) (D : On xs f) (n : Nat) :
    (missing xs (walk f n)).length ≤ n*(missing xs f).length := by
  induction n with
  | zero => simp [missing,walk]
  | succ n ih =>
    have step := bind_missing xs nd D (walk f n)
    change (missing xs (walk f (n+1))).length≤_ at step
    rw [Nat.succ_mul]
    omega

theorem restore [DecidableEq α] (a b : List α) (na : a.Nodup) (nb : b.Nodup) (sub : a ⊆ b) :
    ∃ missing, (a++missing).Perm b := by
  let present := fun x => decide (x∈a)
  have same : a.Perm (b.filter present) := by
    apply (List.perm_ext_iff_of_nodup na (nb.filter present)).2
    intro x; simp [present]; exact fun h => sub h
  exact ⟨_,(same.append_right _).trans (List.filter_append_perm present b)⟩

theorem size_partition (xs : List α) (f : α→Option β) :
    xs.length=(xs.filterMap f).length+(missing xs f).length := by
  induction xs with
  | nil => simp [missing]
  | cons x xs ih => cases fx : f x <;> simp [missing,List.filter,List.filterMap,fx] at * <;> omega

theorem walk_context {xs : List α} {f : α→Option α} (D : On xs f) (n : Nat) : On xs (walk f n) := by
  induction n with
  | zero =>
    constructor
    · intro x hx y h; simpa [walk] using (show x=y by simpa [walk] using h) ▸ hx
    · intro x hx z hz y h q; simp [walk] at h q; exact h.trans q.symm
  | succ n ih =>
    constructor
    · intro x hx y h
      obtain ⟨z,p,q⟩ := Option.bind_eq_some_iff.mp h
      exact ih.closed _ (D.closed _ hx _ p) _ q
    · intro x hx x' hx' y f1 f2
      obtain ⟨z,p,q⟩ := Option.bind_eq_some_iff.mp f1
      obtain ⟨z',p',q'⟩ := Option.bind_eq_some_iff.mp f2
      have same := ih.injective _ (D.closed _ hx _ p) _ (D.closed _ hx' _ p') _ q q'
      subst z'; exact D.injective _ hx _ hx' _ p p'

private theorem sources_identity (xs : List α) (f : α→Option α) (left right : α→β)
    (matchP : ∀x∈xs, ∀y, f x=some y → right x=left y) :
    (xs.filterMap f).map left = (xs.filter (fun x => (f x).isSome)).map right := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => matchP y (List.mem_cons_of_mem _ hy))
    cases h : f x with
    | none => simpa [List.filterMap,List.filter,h] using tail
    | some y =>
      have rel := matchP _ List.mem_cons_self _ h
      simp [List.filterMap,List.filter,h,rel,tail]

/-- Two port populations connected by a partial shift agree after inserting
at most one missing value per failed input on each side. -/
theorem margins [DecidableEq α] (xs : List α) (nd : xs.Nodup) (f : α→Option α)
    (D : On xs f) (left right : α→β) (matchP : ∀x∈xs, ∀y, f x=some y → right x=left y) :
    ∃ lo ro, (xs.map left++lo).Perm (xs.map right++ro) ∧
      lo.length=(missing xs f).length ∧ ro.length=(missing xs f).length := by
  let sources := xs.filter (fun x => (f x).isSome)
  let images := xs.filterMap f
  have imageND : images.Nodup := by
    apply List.Pairwise.filterMap _ _ (nd.imp_of_mem (fun hx hy ne => by
      exact (show ∀ z, f _=some z → f _=some z → False from fun z q q' => ne (D.injective _ hx _ hy z q q'))))
    intro x y neq a h b h' eq; subst b; exact neq _ h h'
  have imageSub : images ⊆ xs := by
    intro x hx; obtain ⟨y,hy,yx⟩ := List.mem_filterMap.mp hx; exact D.closed _ hy _ yx
  obtain ⟨l,pl⟩ := restore images xs imageND nd imageSub
  obtain ⟨r,pr⟩ := restore sources xs (nd.filter _) nd (fun x hx => (List.mem_filter.mp hx).1)
  have eq := sources_identity xs f left right matchP
  change images.map left=sources.map right at eq
  have len := size_partition xs f
  have eqLen := congrArg List.length eq
  simp only [List.length_map] at eqLen
  have il := pl.length_eq
  have sl := pr.length_eq
  simp only [List.length_append] at il sl
  refine ⟨r.map right,l.map left,?_,?_,?_⟩
  · have lPerm := pl.map left
    have rPerm := pr.map right
    simp only [List.map_append] at lPerm rPerm
    have start := lPerm.symm.append_right (r.map right)
    have finish := rPerm.append_right (l.map left)
    rw [eq] at start
    have cross : (sources.map right++l.map left++r.map right).Perm
        (sources.map right++r.map right++l.map left) := by
      rw [List.append_assoc,List.append_assoc]
      exact (List.perm_append_comm).append_left _
    exact start.trans (cross.trans finish)
  · rw [List.length_map]; change xs.length=images.length+(missing xs f).length at len; omega
  · rw [List.length_map]; change xs.length=images.length+(missing xs f).length at len; omega

theorem walk_append (f : α→Option α) (a b : Nat) (x : α) :
    walk f (a+b) x=(walk f a x).bind (walk f b) := by
  induction a generalizing x with
  | zero => simp [walk]
  | succ a ih =>
    rw [Nat.succ_add]; simp only [walk]
    cases f x <;> simp [ih]

def position (f : α→Option α) (x : α) (n : Nat) : α := (walk f n x).getD x

theorem prefix_live (f : α→Option α) {x : α} {n : Nat} (good : (walk f n x).isSome)
    (i : Nat) (before : i≤n) : walk f i x=some (position f x i) := by
  cases h : walk f i x with
  | some y => simp [position,h]
  | none =>
    have fin : walk f n x=(walk f i x).bind (walk f (n-i)) := by
      rw [←walk_append]; congr 2; omega
    simp [fin,h] at good

theorem steps_live (f : α→Option α) {x : α} {n : Nat} (good : (walk f n x).isSome)
    (i : Nat) (before : i<n) : f (position f x i)=some (position f x (i+1)) := by
  have old := prefix_live f good i (by omega)
  have fresh := prefix_live f good (i+1) (by omega)
  rw [walk_append,old] at fresh
  simpa [walk] using fresh

theorem match_path (f : α→Option α) (v : Nat→α) {n : Nat} (steps : ∀i<n, f (v i)=some (v (i+1)))
    (i : Nat) (hi : i≤n) : walk f i (v 0)=some (v i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk_append,ih (by omega)]
    simpa [walk] using steps i (by omega)

end DequePartial
