import Splay.PaidInterval
import Splay.ScalarLinear

namespace DequeSplay.Trace
open Forest Finset ScalarMatching
noncomputable section

abbrev initialKeys (H : Trace) (u : Nat) := (H.atTime u).roots

def keyAt (H : Trace) (u : Nat) (i : Fin (H.initialKeys u).length) := (H.initialKeys u)[i.val]
def keyIndex (H : Trace) (u x : Nat) (m : x∈H.initialKeys u) : Fin (H.initialKeys u).length :=
  ⟨(H.initialKeys u).idxOf x,List.idxOf_lt_length_iff.mpr m⟩

@[simp] theorem at_index {H : Trace} {u x : Nat} (m : x∈H.initialKeys u) :
    H.keyAt u (H.keyIndex u x m)=x := by simp [keyAt,keyIndex]

theorem key_strict (H : Trace) (u : Nat) (v : u≤H.n) : StrictMono (H.keyAt u) := by
  intro i j lt
  exact (roots_ordered (H.ordered _ v)).rel_getElem_of_lt i.isLt j.isLt lt

def snapshotField (H : Trace) (u : Nat) (valid : u≤H.n) : Field (H.initialKeys u).length where
  coord := H.keyAt u
  sorted := (H.key_strict u valid).monotone
  seen t j a := let x:=H.keyAt u j
    x≤a ∨ t<u ∨ (t≤H.n ∧ H.Follow u t x ∧ (H.atTime t).Reaches x a)
  upper := by
    intro t j a b ab h
    rcases h with h|h|⟨v,fol,reach⟩
    · exact .inl (h.trans ab)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨v,fol,reach.mono ab⟩)
  later := by
    intro t j a h
    rcases h with h|h|⟨val,fol,reach⟩
    · exact .inl h
    · exact .inr (.inl (by omega))
    · by_cases early : t<u
      · exact .inr (.inl early)
      have ux : u≤t := by omega
      have age := H.live_before_death val reach.key
      have alive := H.survives_until ux (by omega) (root_mem fol.1) (by omega)
      have prev : H.Follow u t (H.keyAt u j) := ⟨fol.1,fun s us st=>fol.2 s us (by omega)⟩
      have none := fol.2 t ux (by omega)
      exact .inr (.inr ⟨by omega,prev,(H.step t (by omega)).extent_step (H.ordered _ (by omega)) alive none reach⟩)

theorem cutPair_geometry {H : Trace} {u t : Nat} (valid : t<H.n) (_uValid : u≤H.n)
    {p z : Nat} (paid : (p,z)∈H.cutPairs u t) :
    u≤t ∧ H.op t=.pop t ∧ t<p ∧ p<z ∧
    p∈(H.atTime t).roots ∧ z∈(H.atTime t).roots ∧ H.Follow u t p ∧ H.Follow u t z := by
  obtain ⟨ut,pair,pf,zf⟩ := mem_cutPairs.mp paid
  obtain ⟨op,edge⟩ := H.capture_installs valid pair
  have next := (H.atTime (t+1)).edge_labels edge
  have late := H.live_before_death (by omega) next.1
  obtain ⟨pVis,zVis,pz,_⟩ := (H.capture_path pair).interior (H.ordered _ (by omega))
  exact ⟨ut,op,by omega,pz,pVis,zVis,pf,zf⟩

theorem cutPairs_shape {H : Trace} {u t} {C s : Forest} (time : u≤t)
    (op : H.op t=.pop t) (shape : H.atTime t=cons t C s) :
    H.cutPairs u t=s.links.filter (fun p=>by classical exact decide (H.Follow u t p.1 ∧ H.Follow u t p.2)) := by
  classical simp [cutPairs,time,pairs,op,shape]

theorem paid_ordinal {H : Trace} {u t} (time : u≤t) (valid : t<H.n) (op : H.op t=.pop t)
    {C s : Forest} (shape : H.atTime t=cons t C s) :
    (H.cutPairs u t).Pairwise (fun p q=>p.2<q.1) := by
  classical
  rw [cutPairs_shape time op shape]
  have ord := H.ordered t (by omega)
  rw [shape] at ord
  exact (links_ordered (List.pairwise_append.mp (List.pairwise_cons.mp ord).2).2.1).sublist (List.filter_sublist ..)

theorem cone_member {H : Trace} {u t p z} (uv : u≤H.n) (tv : t<H.n)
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

end
end DequeSplay.Trace

