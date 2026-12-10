import Splay.RelaxedPool

/-! Physical owner columns in temporal order. A donor has just one persistent
acquisition of a given target, and its death time is its genuine name. -/
namespace DequeSplay.Relaxed
open CohortBudget
namespace Trace
variable {κ : Nat}

def HasOwner (H : Trace κ) (y p : Nat) := ∃e : H.Receipt, e.donor=p ∧ e.target=y

noncomputable def owners (H : Trace κ) (y : Nat) : List Nat := by
  classical
  exact (List.range H.n).filter (fun p=>decide (H.HasOwner y p))

noncomputable def ownerColumns (H : Trace κ) : List (Nat×List Nat) :=
  (List.range H.n).map (fun y=>(y,H.owners y))

theorem owner_mem (H : Trace κ) {p y} : p∈H.owners y ↔ H.HasOwner y p := by
  classical
  simp only [owners,List.mem_filter,List.mem_range,decide_eq_true_eq]
  refine ⟨And.right,fun hp=>⟨?_,hp⟩⟩
  obtain ⟨e,rfl,_⟩ := hp
  exact e.valid

theorem owner_order (H : Trace κ) (y : Nat) : (H.owners y).Pairwise (·<·) :=
  List.pairwise_lt_range.filter _

theorem owner_target_bound {H : Trace κ} (e : H.Receipt) : e.target < H.n := by
  have live := Forest.root_mem e.released
  have valid := e.valid
  exact (H.exact_death (by omega : e.donor+1≤H.n) live).1

theorem owners_length (H : Trace κ) (y : Nat) :
    (H.owners y).length=((Finset.univ : Finset H.Receipt).filter (fun e=>e.target=y)).card := by
  classical
  let E := (Finset.univ : Finset H.Receipt).filter (fun e=>e.target=y)
  have nd : (H.owners y).Nodup := (H.owner_order y).imp Nat.ne_of_lt
  have same : (H.owners y).toFinset=E.image Receipt.donor := by
    ext p
    simp only [List.mem_toFinset,H.owner_mem,HasOwner,E,Finset.mem_image,Finset.mem_filter,
      Finset.mem_univ,true_and]
    aesop
  rw [←List.toFinset_card_of_nodup nd,same]
  apply Finset.card_image_of_injOn
  intro a ma b mb donor
  exact a.same_pair b donor ((Finset.mem_filter.mp ma).2.trans (Finset.mem_filter.mp mb).2.symm)

theorem owner_mass (H : Trace κ) : columnMass H.ownerColumns=Fintype.card H.Receipt := by
  classical
  let f := fun p => ((Finset.univ : Finset H.Receipt).filter (fun e=>e.target=p)).card
  have rangeEq : (List.range H.n).toFinset=Finset.range H.n := by ext v; simp
  have ls := List.sum_toFinset f (List.nodup_range (n:=H.n))
  rw [rangeEq] at ls
  have counts := Finset.card_eq_sum_card_fiberwise (f:=Receipt.target)
    (s:=(Finset.univ : Finset H.Receipt)) (t:=Finset.range H.n)
    (fun e _ => Finset.mem_range.mpr (owner_target_bound e))
  simp only [Finset.card_univ] at counts
  rw [columnMass,ownerColumns,bill_map]
  simp_rw [H.owners_length]
  exact ls.symm.trans counts.symm

theorem owner_end_fee (H : Trace κ) :
    bill H.ownerColumns (fun c=>1+rank H.activity c.1) ≤ 2*H.n := by
  rw [ownerColumns,bill_map]
  apply Nat.le_trans _ H.activity_budget
  apply bill_mono
  intro y _
  have lt : (1+H.activity y).log2<1+H.activity y := (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
  change 1+(1+H.activity y).log2 ≤ 1+H.activity y
  omega

/-- An occupied column step captures the same target from two successive
persistent donors. Donor names are their literal future service dates. -/
structure OwnerTransition (H : Trace κ) (s : OwnerStep) : Prop where
  old : H.HasOwner s.target s.old
  next : H.HasOwner s.target s.next
  increasing : s.old<s.next
  no_middle : ∀p, s.old<p → p<s.next → ¬H.HasOwner s.target p

private theorem adj_sorted {xs : List Nat} (ord : xs.Pairwise (·<·)) (p q : Nat) :
    (p,q)∈adj xs ↔ p∈xs ∧ q∈xs ∧ p<q ∧ ∀z∈xs, p<z → z<q → False := by
  induction xs using adj.induct with
  | case1 => simp [adj]
  | case2 => simp [adj]; omega
  | case3 a b bs ih =>
    have head := (List.pairwise_cons.mp ord).1
    have tail := (List.pairwise_cons.mp ord).2
    have next := (List.pairwise_cons.mp tail).1
    rw [adj,List.mem_cons,ih tail]
    simp only [Prod.mk.injEq,List.mem_cons] at *
    constructor
    · rintro (⟨rfl,rfl⟩|⟨pm,qm,lt,cut⟩)
      · refine ⟨Or.inl rfl,Or.inr (.inl rfl),head _ (.inl rfl),?_⟩
        intro z mem az zb
        rcases mem with rfl|(rfl|mem) <;> first | omega | exact (Nat.not_lt_of_ge (Nat.le_of_lt (next z mem))) zb
      · refine ⟨Or.inr pm,Or.inr qm,lt,?_⟩
        rintro z (rfl|mem) pz zq
        · have := head _ pm; omega
        · exact cut _ mem pz zq
    · rintro ⟨pm,qm,lt,cut⟩
      rcases pm with rfl|pm
      · rcases qm with rfl|(rfl|qm)
        · omega
        · exact .inl ⟨rfl,rfl⟩
        · exact (cut b (.inr (.inl rfl)) (head _ (.inl rfl)) (next _ qm)).elim
      · rcases qm with rfl|qm
        · have := head _ pm; omega
        · exact .inr ⟨pm,qm,lt,fun z mz=>cut z (.inr mz)⟩

theorem owner_step_iff (H : Trace κ) (s : OwnerStep) :
    s∈steps H.ownerColumns ↔ H.OwnerTransition s := by
  constructor
  · intro m
    obtain ⟨c,mc,w⟩ := List.mem_flatMap.mp m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mc
    obtain ⟨⟨p,q⟩,pq,rfl⟩ := List.mem_map.mp w
    obtain ⟨a,b,lt,mid⟩ := (adj_sorted (H.owner_order y) p q).mp pq
    exact ⟨H.owner_mem.mp a,H.owner_mem.mp b,lt,fun z l r own=>mid z (H.owner_mem.mpr own) l r⟩
  · rintro ⟨old,next,lt,none⟩
    obtain ⟨e,ep,ey⟩ := old
    have valid := owner_target_bound e
    apply List.mem_flatMap.mpr
    refine ⟨(s.target,H.owners s.target),List.mem_map.mpr ⟨s.target,List.mem_range.mpr (by omega),rfl⟩,?_⟩
    apply List.mem_map.mpr
    refine ⟨(s.old,s.next),?_,rfl⟩
    exact (adj_sorted (H.owner_order s.target) _ _).mpr
      ⟨H.owner_mem.mpr ⟨e,ep,ey⟩,H.owner_mem.mpr next,lt,fun z mz l r=>none z l r (H.owner_mem.mp mz)⟩


private theorem adj_snd (xs : List Nat) : (adj xs).map Prod.snd = xs.tail := by
  induction xs using adj.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 a b bs ih => simpa [adj] using congrArg (List.cons b) ih

theorem current_nodup (H : Trace κ) :
    ((steps H.ownerColumns).map OwnerStep.current).Nodup := by
  let block := fun y => ((H.owners y).tail.map (fun p=>(p,y)))
  have same (y : Nat) :
      ((adj (H.owners y)).map (fun e=>(e.2,y)))=block y := by
    dsimp [block]
    rw [←adj_snd,List.map_map]
    rfl
  have eq : (steps H.ownerColumns).map OwnerStep.current = (List.range H.n).flatMap block := by
    simp only [steps,ownerColumns,List.flatMap_map,List.map_flatMap,List.map_map,
      Function.comp_def,OwnerStep.current]
    rw [show (fun y => (adj (H.owners y)).map (fun e=>(e.2,y))) = block from funext same]
  rw [eq]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro y _
    apply List.pairwise_map.mpr
    apply ((H.owner_order y).sublist (List.tail_sublist _)).imp
    intro p q lt eq
    exact (Nat.ne_of_lt lt) (Prod.mk.inj eq).1
  · apply List.pairwise_lt_range.imp
    intro x y lt a ma b mb eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ma
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mb
    exact (Nat.ne_of_lt lt) (Prod.mk.inj eq).2

theorem steps_nodup (H : Trace κ) : (steps H.ownerColumns).Nodup :=
  H.current_nodup.of_map _

theorem current_subperm (H : Trace κ) :
    ((steps H.ownerColumns).map OwnerStep.current).Subperm H.rawPairs := by
  apply H.current_nodup.subperm
  intro p m
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,d,t⟩ := ((H.owner_step_iff s).mp ms).next
  have cap := e.pair
  rw [d,t] at cap
  exact List.mem_flatMap.mpr ⟨e.acquire,List.mem_range.mpr (lt_trans e.before e.valid),cap⟩

end Trace
end DequeSplay.Relaxed
