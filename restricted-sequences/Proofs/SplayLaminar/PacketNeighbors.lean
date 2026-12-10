import SplayLaminar.PacketSweep

namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayLaminar.Arm.Capped SplayTraversal.Fringe Finset
noncomputable section

def nearPairs : NearMatch → List (Nat×Nat)
 | .source ..=>[]
 | .single _ _ m=>nearPairs m
 | .pair b _ a _ m=>(a,b)::nearPairs m

def ends (m : NearMatch) := (nearKeys m).toFinset

theorem pair_edges (m : NearMatch) (a b : Nat) : (a,b)∈nearPairs m ↔ (b,some a)∈captured m := by
  induction m with
  | source x t => simp [nearPairs,captured]
  | single z Z m ih => exact ih
  | pair y Y x X m ih=>
    simp only [nearPairs,captured,List.mem_cons,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,
      Option.some.injEq,←ih]
    tauto

theorem near_inorder {m : NearMatch} {z : Nat} (h:z∈ends m) : z∈m.before.inorder := by
  exact (spine_members _).1 _ (near_spine m ▸ List.mem_toFinset.1 h)

private theorem higher (m : NearMatch) (a b z : Nat) (h:Neighbors (ends m) a b)
    (above : ∀x∈ends m,x<z) : Neighbors (insert z (ends m)) a b := by
  obtain ⟨am,bm,ab,adj⟩:=h
  refine ⟨mem_insert_of_mem am,mem_insert_of_mem bm,ab,?_⟩
  intro k km
  rcases mem_insert.1 km with rfl|km
  · have aa:=above a am;have bb:=above b bm;omega
  · exact adj k km

theorem pair_adjacent (m : NearMatch) (ord:m.before.Ordered) {a b : Nat} (h:(a,b)∈nearPairs m) :
    Neighbors (ends m) a b := by
  induction m with
  | source x r=>simp [nearPairs] at h
  | single z Z m ih=>
    obtain ⟨ol,_,left,_⟩:=node_bounds ord
    have hi:=higher m a b z (ih ol h) (fun x xm=>left x (near_inorder xm))
    simpa [ends,nearKeys] using hi
  | pair y Y x X m ih=>
    obtain ⟨inner,_,upper,_⟩:=node_bounds ord
    obtain ⟨ol,_,lower,_⟩:=node_bounds inner
    have xy:x<y:=upper _ (by simp [inorder])
    have all:∀z∈ends m,z<x:=fun z zm=>lower z (near_inorder zm)
    rcases List.mem_cons.1 h with eq|tail
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      refine ⟨by simp [ends,nearKeys],by simp [ends,nearKeys],xy.ne,?_⟩
      intro z zm
      simp only [ends,nearKeys,List.toFinset_cons,mem_insert] at zm
      rcases zm with rfl|rfl|zm
      · omega
      · omega
      · have:=all z zm;omega
    · have pair:=ih ol tail
      obtain ⟨am,bm,ab,adj⟩:=pair
      refine ⟨by simpa [ends,nearKeys] using Or.inr (Or.inr am : a=x ∨ a∈ends m),
        by simpa [ends,nearKeys] using Or.inr (Or.inr bm : b=x ∨ b∈ends m),ab,?_⟩
      intro z zm
      simp only [ends,nearKeys,List.toFinset_cons,mem_insert] at zm
      rcases zm with rfl|rfl|zm
      · have aa:=all a am;have bb:=all b bm;omega
      · have aa:=all a am;have bb:=all b bm;omega
      · exact adj z zm

theorem member_if_free (t : Tree) {y : Nat} (seen:(y,none)∈holders none t) : y∈leftSpine t := by
  have no : ∀(v : Tree) (a : Nat),(y,none)∉holders (some a) v := by
    intro v
    induction v with
    | nil=>simp [holders]
    | node k l r il ir=>intro a;simp [holders,il,ir]
  induction t with
  | nil=>simp [holders] at seen
  | node k l r il ir=>
    simp only [holders,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq] at seen
    rcases seen with (eq|left)|right
    · simp [leftSpine,eq.1]
    · exact List.mem_cons_of_mem _ (il left)
    · exact (no r k right).elim

theorem free_in_ends (m : NearMatch) {y : Nat} (seen:(y,none)∈holders none m.before) : y∈ends m := by
  exact List.mem_toFinset.2 (near_spine m ▸ member_if_free m.before seen)

#print axioms pair_adjacent
#print axioms free_in_ends
end
end SplayLaminar.Packet
