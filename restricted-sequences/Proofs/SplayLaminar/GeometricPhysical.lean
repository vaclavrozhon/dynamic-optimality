import SplayLaminar.GeometricLayout
import SplayLaminar.LossProjectedOrder
import SplayLaminar.GeometricCost
import SplayLaminar.PublicTraversal

/-! The physical promotion estimate on the literal geometric partition.
Source dates and spatial fields are all derived from the original input. -/
namespace SplayLaminar.Preorder.Retained.Geometric
open BinaryTree SplayTree SplayOrdinary Finset Classical Execution
noncomputable section

theorem geometric_order (H:Execution) {u v a b:Nat} (um:u∈(layout H).roots)
    (vm:v∈(layout H).roots) (same:(layout H).level u=(layout H).level v)
    (uv:u<v) (au:a∈(layout H).inside u) (bv:b∈(layout H).inside v) : a<b := by
  have A:=by_root H um
  have B:=by_root H vm
  have U:=(typed A.1).whole
  have V:=(typed B.1).whole
  have uu:u∈(owner H.input u).ambient:=(congrArg (fun x => x∈(owner H.input u).ambient) A.2).mp (name_in_ambient A.1)
  have vv:v∈(owner H.input v).ambient:=(congrArg (fun x => x∈(owner H.input v).ambient) B.2).mp (name_in_ambient B.1)
  have memU:=keys_mem.1 au
  have memV:=keys_mem.1 bv
  have disjoint {z:Nat} (zu:z∈(owner H.input u).ambient) (zv:z∈(owner H.input v).ambient) : False :=
    uv.ne ((geometric_coordinates H).separate um vm same (keys_mem.2 zu) (keys_mem.2 zv))
  have ub:u<b:=by
    by_contra! le
    exact disjoint uu (whole_convex H.inputBST V memV vv (U.key_mem uu) le uv.le)
  by_contra! le
  exact disjoint (whole_convex H.inputBST U uu memU (V.key_mem memV) ub.le le) memV

theorem owner_before (H:Execution) (i:Fin H.dates) : (layout H).cut ((layout H).owner i) ≤ i.val := by
  have this:=owner_spec H.inputBST (request_in (H.row_mem i.isLt))
  exact first_in H this.1 ((typed this.1).kept.retains this.2)

theorem owner_entry (H:Execution) {u:Nat} (um:u∈(layout H).roots) (valid:(layout H).cut u<H.dates) :
    (layout H).owner ⟨(layout H).cut u,valid⟩=u := by
  have oh:=by_root H um
  have e:=date_spec H ((typed oh.1).whole.key_mem (oh.2 ▸ name_in_ambient oh.1))
  change (owner H.input (H.row (keyDate H u)).key).name=u
  rw [e.2,oh.2]

theorem trees (H:Execution) : (layout H).PieceTrees := by
  refine ⟨?_,?_,geometric_order H,?_,?_,owner_before H,fun h=>owner_entry H h _⟩
  · intro u um
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um
    exact (actual_entry H (List.mem_toFinset.1 pm)).1
  · intro u y um yu
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um
    have m:=List.mem_toFinset.1 pm
    change y∈keys (owner H.input p.name).ambient at yu
    rw [rep_named H m] at yu
    change y∈(H.row (keyDate H p.name)).tree
    rw [(actual_entry H m).2];exact keys_mem.1 yu
  · intro u um
    obtain ⟨p,pm,rfl⟩:=mem_image.1 um
    have m:=List.mem_toFinset.1 pm
    exact ⟨p.ambient,p.top,(typed m).whole,(typed m).kept,owner_iff H m⟩
  · intro i
    exact in_roots H (owner_spec H.inputBST (request_in (H.row_mem i.isLt))).1

theorem nested_entries (H:Execution) {u v y:Nat} (um:u∈(layout H).roots) (vm:v∈(layout H).roots)
    (ne:u≠v) (yu:y∈(layout H).inside u) (yv:y∈(layout H).inside v) :
    (layout H).cut u ≤ (layout H).cut ((layout H).parent v) ∨
    (layout H).cut v ≤ (layout H).cut ((layout H).parent u) := by
  have earlier {u v} (um:u∈(layout H).roots) (vm:v∈(layout H).roots) (yu:y∈(layout H).inside u)
      (yv:y∈(layout H).inside v) (old:(layout H).cut u < (layout H).cut v) :
      (layout H).cut u ≤ (layout H).cut ((layout H).parent v) := by
    by_cases eq:u=(layout H).parent v
    · exact (congrArg (layout H).cut eq).le
    · let i:Fin H.dates:=⟨(layout H).cut u,(trees H).entry um⟩
      apply Nat.le_of_lt (fresh_parent_before H vm (i:=i) ((trees H).ambient um yu) yv old ?_)
      rwa [show (layout H).owner i=u from owner_entry H um _]
  have cn:(layout H).cut u≠(layout H).cut v:=fun eq=>ne ((geometric_coordinates H).inject um vm eq)
  rcases lt_or_gt_of_ne cn with lc|rc
  · exact .inl (earlier um vm yu yv lc)
  · exact .inr (earlier vm um yv yu rc)

def levels (H:Execution) := Nat.log base H.input.num_nodes+1

theorem within_levels (H:Execution) {u} (um:u∈(layout H).roots) : (layout H).level u < levels H :=
  Nat.lt_succ_of_le (parts_spec _ _ (all_cap _) (by_root H um).1).2

theorem geometric_density (H:Execution) (j:Nat) :
    1024^j*((layout H).roots.filter (fun u=>(layout H).level u=j)).card ≤ H.dates := by
  let L:=(all H.input).filter (fun p=>p.level=j)
  have sub:((layout H).roots.filter (fun u=>(layout H).level u=j))⊆L.toFinset.image Piece.name:=by
    intro u um
    obtain ⟨r,eq⟩:=mem_filter.1 um
    have o:=by_root H r
    exact mem_image.2 ⟨_,List.mem_toFinset.2 (List.mem_filter.2 ⟨o.1,by simpa using (show (owner H.input u).level=j from eq)⟩),o.2⟩
  have count:((layout H).roots.filter (fun u=>(layout H).level u=j)).card≤L.length :=
    (card_le_card sub).trans (card_image_le.trans (List.toFinset_card_le _))
  rw [Nat.mul_comm,SplayTraversal.Public.dates_eq]
  exact (Nat.mul_le_mul_right _ count).trans (column_count H.input j)

/-- The total number of genuine promoted loss cells, at any desired
integer precision, over the fixed pieces of the real input. -/
theorem mark_sum (H:Execution) (k:Nat) (kp:0<k) :
    k*(∑j∈range (levels H),((layout H).marks j).card) ≤
      2*k*(1+2*k)*H.dates+4*H.rowCost H.allRows :=
  (layout H).marks_budget (geometric_coordinates H) (geometric_nested H)
    ((trees H).toPhysical (geometric_nested H)) (levels H) H.dates k kp
    (fun _ m=>within_levels H m) (fun j _=>geometric_density H j)

#print axioms mark_sum
end
end SplayLaminar.Preorder.Retained.Geometric
