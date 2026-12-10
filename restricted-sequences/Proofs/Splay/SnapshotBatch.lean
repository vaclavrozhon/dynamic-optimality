import Splay.SnapshotField

namespace DequeSplay.Trace
open Forest Finset ScalarMatching
noncomputable section

theorem source_visible {H : Trace} {u t p z} (uv : u≤H.n) (tv : t<H.n)
    (pair : (p,z)∈H.cutPairs u t) : t∈(H.atTime t).roots := by
  have op := (cutPair_geometry tv uv pair).2.1
  have row := H.step t tv
  rw [op] at row
  obtain ⟨_,C,s,eq,_⟩ := row.next_pop
  simp [eq,roots]

theorem shallow_depth {H : Trace} {u t p z} (uv : u≤H.n) (tv : t<H.n)
    (pair : (p,z)∈H.cutPairs u t) :
    (H.snapshotField u uv).depth t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
      ≤2*(H.cutPairs u t).length+2 := by
  classical
  obtain ⟨ut,op,_⟩ := cutPair_geometry tv uv pair
  have row := H.step t tv
  rw [op] at row
  obtain ⟨_,C,s,shape,_⟩ := row.next_pop
  let paying := (H.snapshotField u uv).cone t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
  let track := fun x=>decide (H.Follow u t x)
  let followed := s.roots.filter track
  have inclusion : paying.image (H.keyAt u) ⊆ followed.toFinset := by
    intro x m; obtain ⟨j,q,rfl⟩ := mem_image.mp m
    obtain ⟨fol,m,lt⟩ := cone_member uv tv pair q
    rw [shape] at m
    have old : H.keyAt u j∈s.roots := (List.mem_cons.mp m).resolve_left (Nat.ne_of_gt lt)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨old,by simpa [track] using fol⟩)
  have bound := card_le_card inclusion
  rw [card_image_of_injective _ (H.key_strict u uv).injective] at bound
  have order := H.ordered t (by omega)
  rw [shape] at order
  have tail := (List.pairwise_append.mp (List.pairwise_cons.mp order).2).2.1
  have subtree : s.roots⊆(H.atTime t).roots := by rw [shape]; intro x m; simp [roots,m]
  have intv : Interval (fun x=>track x=true) s.roots := by
    intro x xm y ym z zm xy yz a b
    have := H.follow_between ut (by omega) xy yz (of_decide_eq_true a) (of_decide_eq_true b)
      (subtree xm) (subtree ym) (subtree zm)
    simpa [track] using this
  have residual := interval_count tail track intv
  have same := cutPairs_shape ut op shape
  have c : s.links.filter (fun a=>track a.1 && track a.2)=H.cutPairs u t := by
    rw [same]; simp [track]
  rw [c] at residual
  exact le_trans bound (le_trans (List.toFinset_card_le followed) residual)

def batchAt (H : Trace) (u : Nat) (uv : u≤H.n) (t : ℕ) (tv : t<H.n) :
    Batch (H.snapshotField u uv) 4 t (H.cutPairs u t).length := by
  classical
  let links := H.cutPairs u t
  let entry := fun i : Fin links.length=>links[i.val]
  have occ (i : Fin links.length) : entry i∈H.cutPairs u t := List.getElem_mem ..
  let p := fun i : Fin links.length => H.keyIndex u (entry i).1 (mem_cutPairs.mp (occ i)).2.2.1.1
  let z := fun i : Fin links.length => H.keyIndex u (entry i).2 (mem_cutPairs.mp (occ i)).2.2.2.1
  have pval (i : Fin links.length) : H.keyAt u (p i)=(entry i).1 := at_index _
  have zval (i : Fin links.length) : H.keyAt u (z i)=(entry i).2 := at_index _
  refine ⟨t,p,z,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; apply (H.key_strict u uv).lt_iff_lt.mp
    rw [pval,zval]; exact (cutPair_geometry tv uv (occ i)).2.2.2.1
  · intro i j ij; apply (H.key_strict u uv).lt_iff_lt.mp
    rw [zval,pval]
    obtain ⟨ut,op,_⟩ := cutPair_geometry tv uv (occ i)
    have row := H.step t tv; rw [op] at row
    obtain ⟨_,C,s,shape,_⟩ := row.next_pop
    exact (paid_ordinal ut tv op shape).rel_getElem_of_lt i.isLt j.isLt ij
  · intro i
    change t≤H.keyAt u (p i)
    rw [pval]; exact (cutPair_geometry tv uv (occ i)).2.2.1.le
  · intro i
    change _ ∨ t<u ∨ _
    right; right; rw [pval]
    obtain ⟨ut,op,tp,pz,pr,zr,pf,zf⟩ := cutPair_geometry tv uv (occ i)
    exact ⟨tv.le,pf,.inl ⟨pr,t,source_visible uv tv (occ i),le_rfl⟩⟩
  · intro i
    change _ ∨ t<u ∨ _
    right; right; rw [zval]
    obtain ⟨ut,op,tp,pz,pr,zr,pf,zf⟩ := cutPair_geometry tv uv (occ i)
    exact ⟨tv.le,zf,.inl ⟨zr,t,source_visible uv tv (occ i),le_rfl⟩⟩
  · intro i
    change ¬(H.keyAt u (z i)≤H.keyAt u (p i) ∨ t+1<u ∨ _)
    rw [pval,zval]
    obtain ⟨ut,_,_,pz,_⟩ := cutPair_geometry tv uv (occ i)
    change (entry i).1<(entry i).2 at pz
    rintro (eq|lt|⟨_,_,reach⟩)
    · exact (not_le_of_gt pz) eq
    · omega
    · have edge := (H.capture_installs tv (mem_cutPairs.mp (occ i)).2.1).2
      change (H.atTime (t+1)).Reaches _ (H.keyAt u (p i)) at reach
      rw [pval] at reach
      exact edge_blocks (H.ordered (t+1) (by omega)) edge reach
  · intro i j ij atP
    have inside : j∈(H.snapshotField u uv).cone t (p i) := Field.mem_cone.mpr ⟨ij.le,atP⟩
    obtain ⟨fol,visible,_⟩ := cone_member uv tv (occ i) inside
    exact .inr (.inr ⟨tv.le,fol,.inl ⟨visible,t,source_visible uv tv (occ i),le_rfl⟩⟩)
  · intro i
    have depth := shallow_depth uv tv (occ i)
    change (H.snapshotField u uv).depth t (p i)≤4*links.length
    change (H.snapshotField u uv).depth t (p i)≤2*links.length+2 at depth
    have pos : i.val<links.length := i.isLt
    omega

end
end DequeSplay.Trace

