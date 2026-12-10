import SplayTraversal.DateRecords

/-! Each previously seen date strictly above the source date contributes one
new mandatory mark per side on which it occurs on the actual search path. -/
namespace SplayTraversal.Physical.Date
open BinaryTree SplayTree SplayOrdinary Finset
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem heap_sub {h A T} (sub : WholeSubtree A T) (heap : Heap h T) : Heap h A := by
  induction sub with
  | root => exact heap
  | left _ ih => exact ih heap.2.2.1
  | right _ ih => exact ih heap.2.2.2

theorem seen_dominates {T : BinaryTree Nat} {h : Height} {x y : Nat}
    (bst : T.IsBST) (heap : Heap h T) (has : x∈T) (seen : y∈visited T x) :
    ∀z∈T,min x y≤z → z≤ max x y → h z≤h y := by
  obtain ⟨l,r,sub⟩:=exists_original_branch (visited_mem seen)
  have inside:= (hit_root_iff bst has sub).1 seen
  have localHeap:=heap_sub sub heap
  intro z zm lo hi
  have within:=interval_subtree sub bst inside (.here : y∈(node y l r : BinaryTree Nat)) zm lo hi
  rcases mem_node_iff.1 within with rfl|left|right
  · rfl
  · exact localHeap.1 _ left
  · exact localHeap.2.1 _ right

def rayCode (h : Height) (x y : Nat) := (h y,decide (y<x))

/-- For a hot frame, the nearest equal-date key on its side is the unique
strict mark with the same date and comparison direction. -/
theorem marked_on_ray {T : BinaryTree Nat} {h : Height} {x y : Nat}
    (bst : T.IsBST) (heap : Heap h T) (has : x∈T) (seen : y∈visited T x)
    (hot : h x<h y) : ∃z,Strict h T x z ∧ h z=h y ∧ (x<z ↔ x<y) := by
  let D:=T.toKeyList.toFinset.filter (fun z=>min x y≤z ∧ z≤ max x y ∧ h z=h y)
  let dist:=fun z : Nat=>(x-z)+(z-x)
  have yD : y∈D:=Finset.mem_filter.2
    ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 (visited_mem seen)),min_le_right ..,le_max_right ..,rfl⟩
  have finite : (D.image dist).Nonempty := ⟨_,mem_image_of_mem _ yD⟩
  obtain ⟨z,zD,distEq⟩:=mem_image.1 ((D.image dist).min'_mem finite)
  obtain ⟨inList,zm,zu,date⟩:=mem_filter.1 zD
  have nz : z≠x:=by intro eq;subst z;omega
  refine ⟨z,⟨mem_iff_mem_toKeyList.2 (List.mem_toFinset.1 inList),?_⟩,date,by omega⟩
  intro k km diff lo hi
  have low : min x y≤k:=by omega
  have high : k≤ max x y:=by omega
  have weak:=seen_dominates bst heap has seen k km low high
  by_contra! fail
  have kD : k∈D:=Finset.mem_filter.2
    ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 km),low,high,by omega⟩
  have closer:= (D.image dist).min'_le _ (mem_image_of_mem dist kD)
  rw [←distEq] at closer
  dsimp [dist] at closer
  omega

def signedDates (h : Height) (T : BinaryTree Nat) (x : Nat) : Finset (Int×Bool) :=
  ((visited T x).toFinset.filter (fun y=>h x<h y)).image (rayCode h x)

private theorem source_mark {T : BinaryTree Nat} {x : Nat} (h : Height) (has : x∈T) : x∈marks h T x :=
  mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 has),
    has,fun z _ ne lo hi=>by simp at lo hi;omega⟩

/-- A tree-free count of records once the genuine comparison path and its
old dates are known. Dates equal to the queried key's date contribute only
the queried key itself. -/
theorem marks_card_eq_signedDates {T : BinaryTree Nat} {h : Height} {x : Nat}
    (bst : T.IsBST) (heap : Heap h T) (has : x∈T) :
    (marks h T x).card=1+(signedDates h T x).card := by
  let M := (marks h T x).erase x
  have punctured : M.card+1=(marks h T x).card := card_erase_add_one (source_mark h has)
  have inj : Set.InjOn (rayCode h x) (M : Set Nat) := by
    intro y ym z zm eq
    obtain ⟨ny,ma⟩:=Finset.mem_erase.1 ym
    obtain ⟨nz,mb⟩:=Finset.mem_erase.1 zm
    have a:Strict h T x y := (Finset.mem_filter.1 ma).2
    have b:Strict h T x z := (Finset.mem_filter.1 mb).2
    have dates:=congrArg Prod.fst eq
    have dirs:=congrArg Prod.snd eq
    change h y=h z at dates
    have dir : (y<x ↔ z<x) := by simpa [rayCode] using dirs
    by_contra dif
    by_cases near : min x y≤z ∧ z≤ max x y
    · have ord:=a.2 z b.1 (Ne.symm dif) near.1 near.2;omega
    · have ord:=b.2 y a.1 dif (by omega) (by omega);omega
  have eq : M.image (rayCode h x)=signedDates h T x := by
    ext c
    constructor
    · intro mem
      obtain ⟨y,ym,rfl⟩:=mem_image.1 mem
      obtain ⟨ne,ma⟩:=Finset.mem_erase.1 ym
      have s:Strict h T x y := (Finset.mem_filter.1 ma).2
      have hotter:=s.2 x has (Ne.symm ne) (min_le_left ..) (le_max_left ..)
      exact mem_image.2 ⟨y,mem_filter.2 ⟨List.mem_toFinset.2 (strict_seen bst heap has s),hotter⟩,rfl⟩
    · intro mem
      obtain ⟨y,ym,rfl⟩:=mem_image.1 mem
      obtain ⟨hit,hot⟩:=mem_filter.1 ym
      obtain ⟨z,s,d,f⟩:=marked_on_ray bst heap has (List.mem_toFinset.1 hit) hot
      refine mem_image.2 ⟨z,mem_erase.2 ⟨?_,mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 s.1),s⟩⟩,?_⟩
      · intro same;subst z;omega
      · have zz:z≠x:=by intro same;subst z;omega
        have yy:y≠x:=by intro same;subst y;omega
        have side:z<x ↔ y<x:=by omega
        simp [rayCode,d,propext side]
  have size:=Finset.card_image_of_injOn inj
  rw [eq] at size
  omega

end
#print axioms marks_card_eq_signedDates
end SplayTraversal.Physical.Date
