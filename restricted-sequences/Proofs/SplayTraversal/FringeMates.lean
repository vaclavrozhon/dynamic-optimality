import SplayTraversal.FringeSingleCost

namespace SplayTraversal.Fringe
open BinaryTree SplayTree SplayTraversal.Physical
open DequeSplay.StaticPath (search_facts Direction)

inductive Mates : List (Frame Nat)→Nat→Nat→Prop where
  | this (f g : Frame Nat) (fs : List (Frame Nat)) : Mates (f::g::fs) f.key g.key
  | flip (f g : Frame Nat) (fs : List (Frame Nat)) : Mates (f::g::fs) g.key f.key
  | later {fs : List (Frame Nat)} {a b : Nat} (f g : Frame Nat)
      (old : Mates fs a b) : Mates (f::g::fs) a b

theorem mates_adj {fs : List (Frame Nat)} {a b : Nat} (m : Mates fs a b) :
    Adjacent a b (rayKeys fs) := by
  induction m with
  | this f g fs =>
    exact ⟨rayKeys fs,[],.inr (by simp [rayKeys,List.append_assoc])⟩
  | flip f g fs =>
    exact ⟨rayKeys fs,[],.inl (by simp [rayKeys,List.append_assoc])⟩
  | later f g _ ih=>
    have more:=adjacent_append ih [g.key,f.key]
    simpa [rayKeys,List.append_assoc] using more

theorem frame_not_source {T : BinaryTree Nat} {x q : Nat} (bst : T.IsBST) (whereQ : q∈rayKeys (descend T x).2) :
    q≠x := by
  obtain ⟨f,mem,eq⟩:=List.mem_map.mp (List.mem_reverse.mp whereQ)
  have dir:=(search_facts x T bst).dirs f mem
  rcases f with ⟨d,k,s⟩
  cases d with
  | L => exact eq ▸ (dir.1 rfl).ne'
  | R => exact eq ▸ (dir.2 rfl).ne

theorem singleton_mates {lo hi y : Nat} (fs : List (Frame Nat))
    (h : (y,.single)∈frameTape lo hi fs) :
    Top y (rayKeys fs) ∨ ∃q,¬(lo≤q ∧ q≤hi) ∧ Mates fs y q := by
  induction fs using List.twoStepInduction with
  | nil=>simp [frameTape] at h
  | singleton f=>
    by_cases fsel:lo≤f.key ∧ f.key≤hi
    · have eq:y=f.key := by simpa [frameTape,select,fsel,taggedPair] using h
      exact .inl ⟨[],by simp [rayKeys,eq]⟩
    · simp [frameTape,select,fsel,taggedPair] at h
  | cons_cons f g fs ih=>
    change (y,.single)∈frameTape lo hi fs++taggedPair (select lo hi f.key) (select lo hi g.key) at h
    rcases List.mem_append.mp h with old|new
    · obtain top|⟨q,out,m⟩:=ih old
      · left; simpa [rayKeys,List.append_assoc] using top_append top [g.key,f.key]
      · exact .inr ⟨q,out,.later f g m⟩
    · obtain ⟨eq,out⟩|⟨eq,out⟩:=tagged_single new
      · exact .inr ⟨g.key,out,eq ▸ .this f g fs⟩
      · exact .inr ⟨f.key,out,eq ▸ .flip f g fs⟩

def HistPartner {m : Nat} (w : Fin m→Nat) (i : Fin m) (T : BinaryTree Nat) (y : Nat) : Prop :=
  ∃d : Fin m,d < i ∧ between (w d) y (w i) ∧ Mates (descend T (w i)).2 y (w d)

/-- Every marked non-extreme interval single without a historic partner has
a real fresh opposite mate. -/
theorem single_fresh_or_paid {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q) (i : Fin m)
    (out : w i<lo ∨ hi<w i) {y : Nat} (own : lo≤y ∧ y≤hi)
    (h : (y,.single)∈frameTape lo hi (descend T (w i)).2)
    (inner : ¬Extreme y (hitsIn lo hi T (w i))) (unpaid : ¬HistPartner w i T y) :
    ∃d : Fin m,i < d ∧ between (w d) y (w i) ∧ w d∈visited T (w i) ∧
      Adjacent y (w d) (visited T (w i)) := by
  rcases singleton_mates _ h with top|⟨q,beyond,mat⟩
  · apply False.elim
    apply inner (top_extreme bst out own _)
    rw [visited_native bst (has i)]
    exact top_append top _
  · have raw:=mates_adj mat
    have both := native_adj_hits raw
    have nq:=frame_not_source bst both.2
    have adj : Adjacent y q (visited T (w i)) := by
      rw [visited_native bst (has i)]
      exact adjacent_append raw _
    have qs: q∈visited T (w i) := (native_adj_hits adj).2
    have actual : between q y (w i) := by
      by_contra bad
      apply inner
      exact mixed_edge_extreme bst out own beyond (by unfold between at *; tauto) nq adj
    obtain ⟨d,eq⟩:=exhaustive q (visited_mem qs)
    have cur:i≠d := by rintro rfl; exact nq eq.symm
    have future : i < d := by
      rcases lt_or_gt_of_ne cur with l|past
      · exact l
      · exact False.elim (unpaid ⟨d,past,eq ▸ actual,eq ▸ mat⟩)
    exact ⟨d,future,eq ▸ actual,eq ▸ qs,eq ▸ adj⟩

theorem extreme_count (E : Finset Nat) (xs : List Nat)
    (seen : ∀y∈E,y∈xs) (extreme : ∀y∈E,Extreme y xs) : E.card≤2 := by
  classical
  let low (y : Nat) : Prop := ∀z∈xs,y≤z
  have lo : (E.filter low).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ma b mb
    obtain ⟨am,small⟩:=Finset.mem_filter.mp ma
    obtain ⟨bm,small'⟩:=Finset.mem_filter.mp mb
    exact le_antisymm (small b (seen _ bm)) (small' a (seen _ am))
  have hi : (E.filter (fun y=>¬low y)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro a ma b mb
    obtain ⟨am,no⟩:=Finset.mem_filter.mp ma
    obtain ⟨bm,no'⟩:=Finset.mem_filter.mp mb
    exact le_antisymm ((extreme _ bm).resolve_left no' _ (seen _ am)) ((extreme _ am).resolve_left no _ (seen _ bm))
  have total:=Finset.card_filter_add_card_filter_not (s:=E) (p:=low)
  omega

/-- The true row price of all previously marked interval singles is at most
three plus the number actually paired to a previously queried opposite key. -/
theorem marked_singles_cost {m lo hi : Nat} {T : BinaryTree Nat} (w : Fin m→Nat)
    (bst : T.IsBST) (has : ∀i,w i∈T) (exhaustive : ∀q∈T,∃i,w i=q)
    (av : Avoid231 w) (distinct : Function.Injective w) (i : Fin m) (out : w i<lo ∨ hi<w i)
    (E : Finset Nat) (seen : ∀y∈E,y∈hitsIn lo hi (splaySeq T w i.castSucc) (w i))
    (future : ∀y∈E,∃d : Fin m,i < d ∧ w d=y) (marked : ∀y∈E,Marked T w i lo hi y)
    (single : ∀y∈E,(y,.single)∈frameTape lo hi (descend (splaySeq T w i.castSucc) (w i)).2)
    (paid : Finset Nat) (historic : ∀y∈E,HistPartner w i (splaySeq T w i.castSucc) y→y∈paid) :
    E.card≤3+paid.card := by
  classical
  let t:=splaySeq T w i.castSucc
  let xs:=hitsIn lo hi t (w i)
  let U:=E.filter (fun y=>¬Extreme y xs)
  let D:=U.filter (fun y=>y∉paid)
  have ds : D⊆E := (Finset.filter_subset _ U).trans (Finset.filter_subset _ E)
  have inc : ∀y∈E,lo≤y ∧ y≤hi := by
    intro y h; simpa [inRange] using (List.mem_filter.mp (seen _ h)).2
  have dh : ∀y∈D,∃q : Fin m,i < q ∧ between (w q) y (w i) ∧
      w q∈visited t (w i) ∧ Adjacent y (w q) (visited t (w i)) := by
    intro y dy
    obtain ⟨uy,unpaid⟩:=Finset.mem_filter.mp dy
    obtain ⟨ey,inside⟩:=Finset.mem_filter.mp uy
    apply single_fresh_or_paid w (seq_bst bst _ _) (fun j=>seq_member (has j) _ _) _ i out
      (inc _ ey) (single _ ey) inside (fun h=>unpaid (historic y ey h))
    intro q qm
    apply exhaustive q
    rw [mem_iff_mem_toKeyList,seq_keys] at qm
    exact mem_iff_mem_toKeyList.mpr qm
  have one:=one_fresh_opposite w bst has av distinct i out D (fun _ h=>inc _ (ds h)) (fun _ h=>future _ (ds h))
    (fun _ h=>marked _ (ds h)) (fun _ h=>(List.mem_filter.mp (seen _ (ds h))).1) dh
  let Z:=E.filter (fun y=>Extreme y xs)
  have two:=extreme_count Z xs (fun _ h=>seen _ (Finset.mem_filter.mp h).1)
    (fun _ h=>(Finset.mem_filter.mp h).2)
  have tariff : (U.filter (fun y=>y∈paid)).card≤paid.card :=
    Finset.card_le_card (by intro y h; exact (Finset.mem_filter.mp h).2)
  have hE:=Finset.card_filter_add_card_filter_not (s:=E) (p:=fun y=>Extreme y xs)
  have hU:=Finset.card_filter_add_card_filter_not (s:=U) (p:=fun y=>y∈paid)
  change Z.card+U.card=E.card at hE
  change _+D.card=U.card at hU
  omega

#print axioms marked_singles_cost
end SplayTraversal.Fringe
