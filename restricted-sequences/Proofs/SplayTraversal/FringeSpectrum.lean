import SplayTraversal.FringeLabels
import SplayTraversal.FringeInterior

namespace SplayTraversal.Fringe
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler
open BinaryTree SplayTree SplayTraversal.Physical

def pcolor (f : Nat→Nat) (z : Nat×Role) := f z.1
def colors (f : Nat→Nat) (xs : List Nat) := xs.toFinset.image f
def fiber (f : Nat→Nat) (c : Nat) (X : Finset Nat) := X.filter (fun k=>f k=c)

@[simp] theorem mem_fiber {f : Nat→Nat} {c y : Nat} {X : Finset Nat} :
    y∈fiber f c X ↔ y∈X ∧ f y=c := by simp [fiber]

theorem sparse_fibers (f : Nat→Nat) (C X : Finset Nat) :
    (∑c∈C,(fiber f c X).card)≤X.card := by
  rw [show (∑c∈C,(fiber f c X).card)=_ from Finset.sum_card_fiberwise_eq_card_filter X C f]
  exact Finset.card_le_card (Finset.filter_subset ..)

theorem outside_edges_middle {f : Nat→Nat} (mono : Monotone f) {c : Nat} {xs : List Nat}
    (pos : c∈colors f xs) (internal : c∉(endpointSet xs).image f) {y : Nat} (label : f y=c) :
    middle y xs := by
  classical
  obtain ⟨z,seen,eq⟩:=Finset.mem_image.mp pos
  let X:=xs.toFinset
  have ne:X.Nonempty:=⟨z,seen⟩
  let low:=X.min' ne
  let high:=X.max' ne
  have lo:low∈xs:=List.mem_toFinset.mp (Finset.min'_mem X ne)
  have hi:high∈xs:=List.mem_toFinset.mp (Finset.max'_mem X ne)
  have lmem:low∈endpointSet xs:=Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr lo,
    .inl (fun v h=>Finset.min'_le X v (List.mem_toFinset.mpr h))⟩
  have hmem:high∈endpointSet xs:=Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,
    .inr (fun v h=>Finset.le_max' X v (List.mem_toFinset.mpr h))⟩
  have lz:f low≤f z:=mono (Finset.min'_le X z seen)
  have zh:f z≤f high:=mono (Finset.le_max' X z seen)
  have lneq:f low≠c:=fun e=>internal (Finset.mem_image.mpr ⟨_,lmem,e⟩)
  have hneq:f high≠c:=fun e=>internal (Finset.mem_image.mpr ⟨_,hmem,e⟩)
  exact ⟨⟨_,lo,lt_of_not_ge (fun down=>lneq (by have h:=mono down; omega))⟩,
    ⟨_,hi,lt_of_not_ge (fun up=>hneq (by have h:=mono up; omega))⟩⟩

theorem color_stalls (f : Nat→Nat) (m : Matching)
    (packed : Nonempty (Packing (pcolor f) (tape m))) :
    (colors f (contacts m)).card≤2*((colors f (contacts m)).filter
      (fun c=>!(stalled (colored (pcolor f) c (tape m))))).card+(if contacts m=[] then 0 else 1) := by
  obtain ⟨p⟩:=packed
  let key:=pcolor f
  let active:=colors f (contacts m)
  have supports : p.ids.toFinset=active := by
    ext c
    simp only [List.mem_toFinset,p.support,colors,Finset.mem_image,active]
    constructor
    · rintro ⟨v,mem,eq⟩; refine ⟨v.1,?_,eq⟩
      rw [←tape_keys]; exact List.mem_map.mpr ⟨v,mem,rfl⟩
    · rintro ⟨z,mem,eq⟩
      rw [←tape_keys] at mem
      obtain ⟨a,h,e⟩:=List.mem_map.mp mem
      exact ⟨a,h,(congrArg f e).trans eq⟩
  have decomp:=p.content
  have bp:=blocks_bound m (p.ids.map fun c=>colored key c (tape m)) [] [] (by simpa using decomp.symm)
  have nums : p.ids.length=active.card := by rw [←supports,List.toFinset_card_of_nodup p.distinct]
  have countEq : (p.ids.countP (fun c=>!(stalled (colored key c (tape m)))))=
      (active.filter (fun c=>!(stalled (colored key c (tape m))))).card := by
    rw [←supports,←List.toFinset_filter,List.toFinset_card_of_nodup (p.distinct.filter _)]
    exact List.countP_eq_length_filter ..
  by_cases empty : contacts m=[]
  · simp [empty,colors]
  · simp only [List.length_map,List.countP_map,Function.comp_def] at bp
    change active.card≤2*(active.filter (fun c=>!(stalled (colored key c (tape m))))).card+(if contacts m=[] then 0 else 1)
    rwa [ite_eq_right empty,←nums,←countEq]

theorem native_packed {T : BinaryTree Nat} {lo hi x : Nat} (bst : T.IsBST) (bounds : lo≤hi)
    (out : x<lo ∨ hi<x) (f : Nat→Nat) (mono : Monotone f) (m : Matching)
    (eq : contacts m=hitsIn lo hi T x) : Nonempty (Packing (pcolor f) (tape m)) := by
  have keys : (tape m).map Prod.fst=hitsIn lo hi T x := (tape_keys m).trans eq
  have ord:=spine_order _ (clip_order lo hi T bst)
  rcases out with low|high
  · have h:=(ord.1.sublist (prefix_from_left T bst low bounds).sublist).imp (fun a=>mono (Nat.le_of_lt a))
    rw [←keys,List.pairwise_map] at h
    exact pack_exists _ (fun a b=>b≤a) (fun a b=>le_antisymm b a) _ h
  · have h:=(ord.2.sublist (prefix_from_right T bst high bounds).sublist).imp (fun a=>mono (Nat.le_of_lt a))
    rw [←keys,List.pairwise_map] at h
    exact pack_exists _ (·≤·) (fun a b=>le_antisymm a b) _ h

#print axioms native_packed
#print axioms color_stalls
end SplayTraversal.Fringe
