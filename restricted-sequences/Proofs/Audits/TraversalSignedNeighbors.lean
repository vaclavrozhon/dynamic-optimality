import Audits.TraversalSignedGrid

/-! Recover spatial adjacency in the original rank list from an internal
edge in the signed row. Both array ends retain their independent zero sites. -/
namespace DequeSignedRows

structure Consecutive (keys : List Nat) (a b : Nat) : Prop where
  first : a∈keys
  second : b∈keys
  lt : a<b
  noMiddle : ∀z∈keys,a<z→z<b→False

private theorem step_origin (f : Nat→Site) (last : Site) {a : Nat} {xs : List Nat}
    (ord : (a::xs).Pairwise (·<·)) {e : Site×Site}
    (inE : e∈edges (f a) last (xs.map f)) :
    e.2=last ∨ ∃p q,Consecutive (a::xs) p q ∧ e=(f p,f q) := by
  induction xs generalizing a with
  | nil =>
    have eq : e=(f a,last):=by simpa [edges] using inE
    exact Or.inl (congrArg Prod.snd eq)
  | cons b xs ih =>
    obtain ⟨first,rest⟩:=List.pairwise_cons.mp ord
    rcases List.mem_cons.mp inE with eq|tail
    · refine Or.inr ⟨a,b,⟨by simp,by simp,first _ (by simp),?_⟩,eq⟩
      intro z mz az zb
      rcases List.mem_cons.mp mz with same|m
      · omega
      rcases List.mem_cons.mp m with same|inside
      · omega
      have bz:=(List.pairwise_cons.mp rest).1 z inside;omega
    · rcases ih rest tail with endE|⟨p,q,adj,id⟩
      · exact Or.inl endE
      · refine Or.inr ⟨p,q,⟨List.mem_cons_of_mem _ adj.first,List.mem_cons_of_mem _ adj.second,adj.lt,?_⟩,id⟩
        intro z mz pz zq
        rcases List.mem_cons.mp mz with rfl|m
        · have ap:=first _ adj.first;omega
        · exact adj.noMiddle z m pz zq

theorem edge_origin (f : Nat→Site) (l r : Site) {keys : List Nat}
    (ord : keys.Pairwise (·<·)) {e : Site×Site}
    (inE : e∈edges l r (keys.map f)) :
    e.1=l ∨ e.2=r ∨ ∃a b,Consecutive keys a b ∧ e=(f a,f b) := by
  cases keys with
  | nil => have eq : e=(l,r):=by simpa [edges] using inE
           exact Or.inl (congrArg Prod.fst eq)
  | cons a xs =>
    rcases List.mem_cons.mp inE with eq|m
    · exact Or.inl (congrArg Prod.fst eq)
    · exact Or.inr (step_origin f r ord m)

theorem pointwise_edges (f : Nat→Site) (l r : Site) {keys : List Nat}
    (sorted : keys.Pairwise (·<·)) (cost : Site×Site→Int)
    (a b : Site→Int) (left : ∀s,cost (l,s)≤a l+b s) (right : ∀s,cost (s,r)≤a s+b r)
    (localFee : ∀x y,Consecutive keys x y→cost (f x,f y)≤a (f x)+b (f y)) :
    total (edges l r (keys.map f)) cost ≤ a l+total (keys.map f) (fun s=>a s+b s)+b r := by
  rw [←flow_sum]
  apply int_le_sum
  intro e he
  rcases edge_origin f l r sorted he with leftE|rightE|⟨x,y,adj,rfl⟩
  · obtain ⟨u,v⟩:=e
    change u=l at leftE;subst u;exact left v
  · obtain ⟨u,v⟩:=e
    change v=r at rightE;subst v;exact right u
  · exact localFee x y adj

end DequeSignedRows
