module
public import SplayLaminar.Owners
import Mathlib.Tactic

/-! The surviving names of any atom are a single *physical* key
interval.  Its exact support is the atom intersected with the original
preorder subtree of its next retained owner.  The statement is for an
arbitrary original numeric dictionary, with arbitrary holes in its ranks. -/
@[expose] public section
namespace SplayLaminar.Preorder.Execution
open SplayTree BinaryTree SplayOrdinary Finset Classical
noncomputable section
variable (H : Execution)

theorem request_date {q : Request} (qm : q∈requests H.input) : ∃u,u<H.dates ∧ H.row u=q := by
  obtain ⟨t,tm,eq⟩ := H.query_date (request_in qm)
  exact ⟨t,tm,H.request_unique (H.row_mem tm) qm eq⟩

theorem has_owner {R : Finset Nat} (closed : H.Closed R) (active : (H.rowsOf R).Nonempty)
    {x : Nat} (xm : x∈H.input) : ∃v∈H.rowsOf R, Owns R (H.row v) x := by
  obtain ⟨r,rm⟩ := active
  obtain ⟨rok,ret⟩ := mem_filter.1 rm
  obtain ⟨q,qm,h⟩ := owner_exists H.input R closed
    ⟨_,ret,request_in (H.row_mem (mem_range.1 rok))⟩ xm
  obtain ⟨v,vm,eq⟩ := H.request_date qm
  exact ⟨v,mem_filter.2 ⟨mem_range.2 vm,eq ▸ h.1⟩,eq ▸ h⟩

theorem owned_behind {R : Finset Nat} {s t x : Nat} (sm : s∈H.rowsOf R) (tm : t∈H.rowsOf R)
    (owner : Owns R (H.row s) x) (still : x∈(H.row t).tree) : t ≤ s := by
  by_contra! earlier
  have valid := mem_range.1 (mem_filter.1 tm).1
  rcases owner.2 with eq|drop
  · exact (H.after earlier valid).1 (eq ▸ still)
  · have onInput := (request_branch (H.row_mem (mem_range.1 (mem_filter.1 sm).1))).key_mem (dropped_mem drop)
    exact H.discard_before earlier tm (mem_filter.2 ⟨List.mem_toFinset.2 (mem_iff_mem_toKeyList.1 onInput),drop⟩) still

abbrev atomOwners (R : Finset Nat) (c : Nat) := H.ownRows (H.forkNames R) (H.rowsOf R) c

theorem slab_at_next {R : Finset Nat} (closed : H.Closed R) {c t v : Nat}
    (vm : v∈H.atomOwners R c) (tv : t≤v) (first : ∀u∈H.atomOwners R c,t≤u→v≤u) {y : Nat} :
    H.Alive R c t y ↔ color (H.forkNames R) y=c ∧ y∈(H.row v).tree := by
  obtain ⟨vr,vc⟩ := mem_filter.1 vm
  have validV := mem_range.1 (mem_filter.1 vr).1
  constructor
  · rintro ⟨yc,u,um,tu,h⟩
    refine ⟨yc,?_⟩
    have vcU := (H.owned_color (H.row_mem (mem_range.1 (mem_filter.1 um).1)) h).symm.trans yc
    rcases (first u (mem_filter.2 ⟨um,vcU⟩) tu).eq_or_lt with eq|lt
    · exact eq ▸ owned_inside h
    · exact (H.atom_chain closed vr um lt (vc.trans vcU.symm)).key_mem (owned_inside h)
  · rintro ⟨yc,here⟩
    obtain ⟨u,um,h⟩ := H.has_owner closed ⟨v,vr⟩ ((request_branch (H.row_mem validV)).key_mem here)
    exact ⟨yc,u,um,tv.trans (H.owned_behind um vr h here),h⟩

theorem alive_convex {R : Finset Nat} (closed : H.Closed R) {c t x y z : Nat}
    (ax : H.Alive R c t x) (az : H.Alive R c t z) (xy : x≤y) (yz : y≤z) (ym : y∈H.input) :
    H.Alive R c t y := by
  let due := (H.atomOwners R c).filter (t≤·)
  obtain ⟨xc,owner,om,tOwner,owns⟩ := ax
  have target := (H.owned_color (H.row_mem (mem_range.1 (mem_filter.1 om).1)) owns).symm.trans xc
  have pos : due.Nonempty := ⟨owner,mem_filter.2 ⟨mem_filter.2 ⟨om,target⟩,tOwner⟩⟩
  let v := due.min' pos
  obtain ⟨vm,tv⟩ := mem_filter.1 (due.min'_mem pos)
  have slab := fun w=>H.slab_at_next closed vm tv
    (fun u um tu=>due.min'_le u (mem_filter.2 ⟨um,tu⟩)) (y:=w)
  have bx := ((slab x).1 ⟨xc,owner,om,tOwner,owns⟩).2
  have bz := (slab z).1 az
  apply (slab y).2
  refine ⟨le_antisymm ((color_mono _ yz).trans_eq bz.1) (xc ▸ color_mono _ xy),?_⟩
  have valid := mem_range.1 (mem_filter.1 (mem_filter.1 vm).1).1
  exact whole_convex H.inputBST (request_branch (H.row_mem valid)) bx bz.2 ym xy yz

theorem current_atom {R : Finset Nat} (closed : H.Closed R) {c t x : Nat} (tm : t∈H.rowsOf R)
    (xc : color (H.forkNames R) x=c) (touch : x∈(H.atDate t).hits) :
    H.Alive R c t x ↔ x∈H.freshNames t := by
  have valid := mem_range.1 (mem_filter.1 tm).1
  constructor
  · intro a
    exact (H.mem_fresh valid).2 ⟨touch,(H.fresh_iff valid touch).1 (H.live_fresh a)⟩
  · intro h
    have fresh := ((H.mem_fresh valid).1 h).2
    obtain ⟨u,um,owner⟩ := H.has_owner closed ⟨t,tm⟩ (H.on_input valid touch)
    exact ⟨xc,u,um,H.owned_behind um tm owner fresh,owner⟩

#print axioms slab_at_next
#print axioms alive_convex
#print axioms current_atom
end
end SplayLaminar.Preorder.Execution
