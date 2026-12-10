import SplayTraversal.FringeFrameTape
import SplayTraversal.FringeGoodCount

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

def rayKeys (fs : List (Frame Nat)) : List Nat := (fs.map Frame.key).reverse

def Top (y : Nat) (xs : List Nat) : Prop := ∃tail,xs=y::tail

theorem top_append {y : Nat} {xs : List Nat} (h : Top y xs) (ys : List Nat) : Top y (xs++ys) := by
  obtain ⟨tail,rfl⟩:=h
  exact ⟨tail++ys,rfl⟩

theorem adjacent_append {y z : Nat} {xs : List Nat} (h : Adjacent y z xs) (ys : List Nat) :
    Adjacent y z (xs++ys) := by
  obtain ⟨p,s,h|h⟩:=h
  · exact ⟨p,s++ys,.inl (by simp [h,List.append_assoc])⟩
  · exact ⟨p,s++ys,.inr (by simp [h,List.append_assoc])⟩

theorem tagged_single {lo hi f g y : Nat}
    (h : (y,.single)∈taggedPair (select lo hi f) (select lo hi g)) :
    (y=f ∧ ¬(lo≤g ∧ g≤hi)) ∨ (y=g ∧ ¬(lo≤f ∧ f≤hi)) := by
  by_cases fsel : lo≤f ∧ f≤hi <;> by_cases gsel : lo≤g ∧ g≤hi <;>
    simp_all [select,taggedPair]

theorem singleton_reason {lo hi y : Nat} (fs : List (Frame Nat))
    (h : (y,.single)∈frameTape lo hi fs) :
    Top y (rayKeys fs) ∨ ∃q,¬(lo≤q ∧ q≤hi) ∧ Adjacent y q (rayKeys fs) := by
  induction fs using List.twoStepInduction with
  | nil=>simp [frameTape] at h
  | singleton f=>
    by_cases fsel:lo≤f.key ∧ f.key≤hi
    · have eq:y=f.key := by simpa [frameTape,select,fsel,taggedPair] using h
      exact .inl ⟨[],by simp [rayKeys,eq]⟩
    · simp [frameTape,select,fsel,taggedPair] at h
  | cons_cons f g fs ih=>
    have keys : rayKeys (f::g::fs)=rayKeys fs++[g.key,f.key] := by simp [rayKeys,List.append_assoc]
    rw [keys]
    change (y,.single)∈frameTape lo hi fs++taggedPair (select lo hi f.key) (select lo hi g.key) at h
    rcases List.mem_append.mp h with old|new
    · obtain top|⟨q,out,adj⟩:=ih old
      · exact .inl (top_append top _)
      · exact .inr ⟨q,out,adjacent_append adj _⟩
    · obtain ⟨eq,out⟩|⟨eq,out⟩:=tagged_single new
      · exact .inr ⟨g.key,out,rayKeys fs,[],.inr (by rw [eq])⟩
      · exact .inr ⟨f.key,out,rayKeys fs,[],.inl (by rw [eq])⟩

theorem native_single_reason {T : BinaryTree Nat} {x lo hi y : Nat} (bst : T.IsBST)
    (has : x∈T) (h : (y,.single)∈frameTape lo hi (descend T x).2) :
    Top y (visited T x) ∨ ∃q,¬(lo≤q ∧ q≤hi) ∧ Adjacent y q (visited T x) := by
  rw [visited_native bst has]
  rcases singleton_reason _ h with top|⟨q,out,adj⟩
  · exact .inl (top_append top _)
  · exact .inr ⟨q,out,adjacent_append adj _⟩

theorem native_adj_hits {y q : Nat} {xs : List Nat} (adj : Adjacent y q xs) : y∈xs ∧ q∈xs := by
  obtain ⟨p,s,h|h⟩:=adj <;> simp [h]

private theorem top_depth {T : BinaryTree Nat} {x y : Nat} (top : Top y (visited T x)) :
    dep T y=0 := by
  obtain ⟨xs,h⟩:=top
  cases T with
  | nil=>simp [visited] at h
  | node k l r=>
    by_cases src:x=k
    · simp [visited,src] at h
      simp [dep,h,descend_node_eq]
    · have eq : k=y := by by_cases lt:x<k <;> simp [visited,src,lt] at h <;> tauto
      simp [dep,eq,descend_node_eq]

def Extreme (y : Nat) (xs : List Nat) : Prop :=
  (∀z∈xs,y≤z) ∨ (∀z∈xs,z≤y)

theorem top_extreme {T : BinaryTree Nat} {x lo hi y : Nat} (bst : T.IsBST)
    (out : x<lo ∨ hi<x) (own : lo≤y ∧ y≤hi) (top : Top y (visited T x)) :
    Extreme y (hitsIn lo hi T x) := by
  have d:=top_depth top
  obtain ⟨t,ht⟩:=top
  have seen:y∈visited T x:=by rw [ht]; simp
  rcases out with left|right
  · right; intro z hz
    obtain ⟨h,r⟩:=List.mem_filter.mp hz
    simp [inRange] at r
    by_contra! bad
    have a:=depth_above bst (show x<y by omega) bad seen h
    omega
  · left; intro z hz
    obtain ⟨h,r⟩:=List.mem_filter.mp hz
    simp [inRange] at r
    by_contra! bad
    have a:=depth_below bst bad (show y<x by omega) h seen
    omega

theorem depth_between {T : BinaryTree Nat} {x a b c : Nat} (bst : T.IsBST)
    (abc : a<b ∧ b<c) (same : x<a ∨ c<x) (ha : a∈visited T x) (hb : b∈visited T x)
    (hc : c∈visited T x) : ¬Adjacent a c (visited T x) := by
  intro pair
  have gap:=adjacent_gap bst pair
  rcases same with left|right
  · have h:=depth_above bst left abc.1 ha hb
    have k:=depth_above bst (left.trans abc.1) abc.2 hb hc; omega
  · have h:=depth_below bst abc.1 (abc.2.trans right) ha hb
    have k:=depth_below bst abc.2 right hb hc; omega

theorem adjacent_comm {y z : Nat} {xs : List Nat} (pair : Adjacent y z xs) : Adjacent z y xs := by
  obtain ⟨p,s,h⟩:=pair
  exact ⟨p,s,h.symm⟩

theorem mixed_edge_extreme {T : BinaryTree Nat} {x lo hi y q : Nat} (bst : T.IsBST)
    (out : x<lo ∨ hi<x) (own : lo≤y ∧ y≤hi) (partner : ¬(lo≤q ∧ q≤hi))
    (same : ¬between y q x) (distinct : q≠x) (pair : Adjacent y q (visited T x)) :
    Extreme y (hitsIn lo hi T x) := by
  have ⟨hy,hq⟩:=native_adj_hits pair
  unfold between at same
  by_cases low:q<lo
  · left; intro z hz
    obtain ⟨hit,r⟩:=List.mem_filter.mp hz
    simp [inRange] at r
    by_contra! bad
    exact depth_between bst (a:=q) (b:=z) (c:=y) (by omega) (by omega) hq hit hy (adjacent_comm pair)
  · right; intro z hz
    obtain ⟨hit,r⟩:=List.mem_filter.mp hz
    simp [inRange] at r
    by_contra! bad
    exact depth_between bst (a:=y) (b:=z) (c:=q) (by omega) (by omega) hy hit hq pair

#print axioms native_single_reason
#print axioms mixed_edge_extreme
end SplayTraversal.Fringe
