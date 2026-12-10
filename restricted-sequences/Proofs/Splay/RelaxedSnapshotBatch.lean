import Splay.RelaxedSnapshot
import Splay.RelaxedReceipts

namespace DequeSplay.Relaxed.Trace
open Forest Finset ScalarMatching
variable {q : Nat}
noncomputable section
theorem cutPair_geometry {H : Trace q} {u t : Nat} (valid : t<H.n) (_uValid : u≤H.n)
    {p z : Nat} (paid : (p,z)∈H.cutPairs u t) :
    u≤t ∧ H.op t=.pop t ∧ t<p ∧ p<z ∧
    p∈(H.atTime t).roots ∧ z∈(H.atTime t).roots ∧ H.Follow u t p ∧ H.Follow u t z := by
  obtain ⟨ut,pair,pf,zf⟩ := mem_cutPairs.mp paid
  obtain ⟨op,edge⟩ := H.capture_installs valid pair
  have next := (H.atTime (t+1)).edge_labels edge
  have late := H.live_before_death (by omega) next.1
  obtain ⟨pVis,zVis,pz,_⟩ := (H.capture_path pair).interior (H.ordered _ (by omega))
  exact ⟨ut,op,by omega,pz,pVis,zVis,pf,zf⟩

private theorem pop_shape (H : Trace q) {t : Nat} (tv : t<H.n) (op : H.op t=.pop t) :
    ∃(K : Forest) (m : SpineMatch), H.atTime t=Forest.cons t K m.before ∧ H.atTime (t+1)=K++m.after ∧
      H.pairs t=m.links ∧ m.singles≤q := by
  have step := H.step t tv
  rw [op] at step
  exact step.next_pop.2

theorem paid_ordinal {H : Trace q} {u t} (time : u≤t) (valid : t<H.n) (op : H.op t=.pop t) :
    (H.cutPairs u t).Pairwise (fun p v=>p.2<v.1) := by
  classical
  obtain ⟨K,m,shape,_,members,_⟩:=pop_shape H valid op
  have ord := H.ordered t (by omega)
  rw [shape] at ord
  have sub := (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1
  simp only [cutPairs,time,↓reduceIte,members]
  exact m.charges_ordered sub |>.sublist (List.filter_sublist ..)

theorem cone_member {H : Trace q} {u t p z} (uv : u≤H.n) (tv : t<H.n)
    (pair : (p,z)∈H.cutPairs u t) {i : Fin (H.initialKeys u).length}
    (hit : i∈(H.snapshotField u uv).cone t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)) :
    H.Follow u t (H.keyAt u i) ∧ H.keyAt u i∈(H.atTime t).roots ∧ t<H.keyAt u i := by
  obtain ⟨ut,_,tp,_,pVis,_,pf,_⟩ := cutPair_geometry tv uv pair
  obtain ⟨index,seen⟩ := Field.mem_cone.mp hit
  have ge := (H.key_strict u uv).monotone index
  simp only [at_index] at ge
  change H.keyAt u i≤H.keyAt u (H.keyIndex u p _) ∨ _ at seen
  simp only [at_index] at seen
  by_cases eq : p=H.keyAt u i
  · simpa [←eq] using (show H.Follow u t p ∧ p∈(H.atTime t).roots ∧ t<p from ⟨pf,pVis,tp⟩)
  have bigger : p<H.keyAt u i := lt_of_le_of_ne ge eq
  rcases seen with self|early|⟨_,fol,reach⟩
  · omega
  · omega
  · change (H.atTime t).Reaches _ (H.keyAt u (H.keyIndex u p _)) at reach
    rw [at_index] at reach
    exact ⟨fol,outer_visible (H.ordered _ (by omega)) pVis bigger reach,by omega⟩
theorem source_visible {H : Trace q} {u t p z} (uv : u≤H.n) (tv : t<H.n)
    (pair : (p,z)∈H.cutPairs u t) : t∈(H.atTime t).roots := by
  obtain ⟨_,_,shape,_,_,_⟩:=pop_shape H tv (cutPair_geometry tv uv pair).2.1
  simp [shape,roots]

theorem shallow_depth {H : Trace q} {u t p z} (uv : u≤H.n) (tv : t<H.n)
    (pair : (p,z)∈H.cutPairs u t) :
    (H.snapshotField u uv).depth t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
      ≤2*(H.cutPairs u t).length+q+2 := by
  classical
  obtain ⟨ut,op,_⟩ := cutPair_geometry tv uv pair
  obtain ⟨K,m,shape,_,members,defect⟩ := pop_shape H tv op
  let paying := (H.snapshotField u uv).cone t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
  let track := fun x=>decide (H.Follow u t x)
  let followed := m.before.roots.filter track
  have inclusion : paying.image (H.keyAt u) ⊆ followed.toFinset := by
    intro x v; obtain ⟨j,member,rfl⟩ := mem_image.mp v
    obtain ⟨fol,visible,lt⟩ := cone_member uv tv pair member
    rw [shape] at visible
    have old : H.keyAt u j∈m.before.roots := (List.mem_cons.mp visible).resolve_left (Nat.ne_of_gt lt)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨old,by simpa [track] using fol⟩)
  have bound := card_le_card inclusion
  rw [card_image_of_injective _ (H.key_strict u uv).injective] at bound
  have order := H.ordered t (by omega)
  rw [shape] at order
  have tail := (List.pairwise_append.mp (List.pairwise_cons.mp order).2).2.1
  have subtree : m.before.roots⊆(H.atTime t).roots := by rw [shape]; intro x m; simp [roots,m]
  have intv : Interval (fun x=>track x=true) m.before.roots := by
    intro x xm y ym z zm xy yz a b
    have := H.follow_between ut (by omega) xy yz (of_decide_eq_true a) (of_decide_eq_true b)
      (subtree xm) (subtree ym) (subtree zm)
    simpa [track] using this
  have residual := m.interval_count tail track intv
  have c : m.links.filter (fun a=>track a.1 && track a.2)=H.cutPairs u t := by
    simp [cutPairs,ut,members,track]
  rw [c] at residual
  change followed.length≤_ at residual
  exact bound.trans ((List.toFinset_card_le followed).trans (residual.trans (by omega)))

def batchAt (H : Trace q) (u : Nat) (uv : u≤H.n) (t : ℕ) (tv : t<H.n) :
    Batch (H.snapshotField u uv) (q+4) t (H.cutPairs u t).length := by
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
    exact (paid_ordinal ut tv op).rel_getElem_of_lt i.isLt j.isLt ij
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
    change (H.snapshotField u uv).depth t (p i)≤(q+4)*links.length
    change (H.snapshotField u uv).depth t (p i)≤2*links.length+q+2 at depth
    have pos : 1≤links.length := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
    have qe := Nat.mul_le_mul_left q pos
    nlinarith

end
end DequeSplay.Relaxed.Trace
