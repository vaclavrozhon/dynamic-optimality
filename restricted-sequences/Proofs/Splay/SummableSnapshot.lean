import Splay.SummableMask
import Splay.RelaxedLag

namespace DequeSplay.Relaxed.Trace.Summable
open Forest ScalarMatching Finset
variable {κ : Nat}
noncomputable section

private def IsMask (H : Trace κ) (t : Nat) (m : SpineMatch) : Prop :=
  ∃ K,H.atTime t=.cons t K m.before ∧ H.pairs t=m.links

private theorem has_mask (H : Trace κ) (t : Nat) (non : H.pairs t≠[]) :
    ∃m,IsMask H t m := by
  have valid : t<H.n := by by_contra! lt; exact non (H.outside t lt)
  have source : H.op t=.pop t := by
    have step:=H.step t valid
    generalize a:H.atTime t=s at step
    generalize b:H.op t=op at step
    generalize c:H.pairs t=ps at step
    generalize d:H.atTime (t+1)=nxt at step
    cases step <;> simp_all
  have step:=H.step t valid
  rw [source] at step
  obtain ⟨kids,m,eq,_,links,_⟩:=step.next_pop.2
  exact ⟨m,kids,eq,links⟩

def mask (H : Trace κ) (t : Nat) : SpineMatch := by
  classical exact if h:H.pairs t≠[] then (has_mask H t h).choose else .done

theorem mask_eq {H : Trace κ} {t : Nat} (non : H.pairs t≠[]) :
    ∃K,H.atTime t=.cons t K (mask H t).before ∧ H.pairs t=(mask H t).links := by
  classical simpa [mask,non,IsMask] using (has_mask H t non).choose_spec

def Good (H : Trace κ) (u t d : Nat) := ∃e∈H.cutPairs u t,e∉(mask H t).marked d

theorem shallow_depth {H : Trace κ} {u t p z d} (good : Good H u t d) (uv : u≤H.n) (tv : t<H.n)
    (pair : (p,z)∈H.cutPairs u t) :
    (H.snapshotField u uv).depth t (H.keyIndex u p (mem_cutPairs.mp pair).2.2.1.1)
      ≤(3*d+2)*(H.cutPairs u t).length := by
  classical
  obtain ⟨ut,op,_⟩ := cutPair_geometry tv uv pair
  let m:=mask H t
  obtain ⟨K,shape,members⟩:=mask_eq (List.ne_nil_of_mem (mem_cutPairs.mp pair).2.1)
  change H.atTime t=.cons t K m.before at shape
  change H.pairs t=m.links at members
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
  obtain ⟨⟨a,b⟩,capture,safe⟩:=good
  have live:=mem_cutPairs.mp capture
  have win : (a,b)∈m.links:=members ▸ live.2.1
  have pa : track a=true:=by simpa [track] using live.2.2.1
  have pb : track b=true:=by simpa [track] using live.2.2.2
  have residual:=m.tracked_regular tail track intv d win pa pb safe
  have c : m.links.filter (fun a=>track a.1 && track a.2)=H.cutPairs u t := by
    simp [cutPairs,ut,members,track]
  rw [c] at residual
  change followed.length≤_ at residual
  exact bound.trans ((List.toFinset_card_le followed).trans residual)

def batchAt (H : Trace κ) (u : Nat) (uv : u≤H.n) (t : Nat) (tv : t<H.n)
    (d : Nat) (use : Good H u t d) :
    Batch (H.snapshotField u uv) (3*d+2) t (H.cutPairs u t).length := by
  let B:=H.batchAt u uv t tv
  exact ⟨B.u,B.p,B.z,B.az,B.apart,B.low,B.pSeen,B.zSeen,B.moved,B.clean,fun i=>by
    let v:=(H.cutPairs u t)[i.val]
    have present : v∈H.cutPairs u t := List.getElem_mem ..
    exact shallow_depth use uv tv present⟩

def chosen (H : Trace κ) (u t d : Nat) : List (Nat×Nat) := by
  classical exact if Good H u t d then H.cutPairs u t else []

def program (H : Trace κ) (u d : Nat) (uv : u≤H.n) : Program (H.initialKeys u).length (3*d+2) := by
  classical exact {
    field := H.snapshotField u uv
    count t := if t<H.n then (chosen H u t d).length else 0
    batch t := by
      split <;> rename_i v
      · by_cases use : Good H u t d
        · simpa [chosen,use] using batchAt H u uv t v d use
        · simpa [chosen,use] using Batch.empty (H.snapshotField u uv) (3*d+2) t
      · exact Batch.empty _ _ _ }

theorem snapshot_cost (H : Trace κ) (u d : Nat) (v : u≤H.n) :
    (∑t∈Finset.range H.n,(chosen H u t d).length)≤200000*(3*d+2)*(H.atTime u).roots.length := by
  classical
  have bound:=(program H u d v).linear (by omega) H.n
  unfold Program.cost at bound
  convert bound using 1
  apply Finset.sum_congr rfl
  intro t tm
  simp [program,Finset.mem_range.mp tm]

end
end DequeSplay.Relaxed.Trace.Summable
