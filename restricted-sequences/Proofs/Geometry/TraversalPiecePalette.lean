import Geometry.TraversalPieceDomain

/-! In an original port the retained-key color is constant. This translates
the native contact tally to a finite set of (source rank, retained color). -/
namespace DequeSplit.Fringe.Cut
open DequeSplit BinaryTree SplayLaminar.Preorder
open SplayLaminar.Preorder.Retained (keys keys_mem)
open Finset
noncomputable section

theorem cover_interval (F : Cut) (b y : Nat) (lo : b≤y) (hi : y<b+F.fine.size) :
    ∃g∈F.intervals b,g.holds y := by
  induction F generalizing b with
  | empty => simp [fine,Tree.size] at hi;omega
  | port l s d r =>
    exact ⟨⟨b,b+(l.size+1+r.size)⟩,by simp [intervals,labelledCells],lo,hi⟩
  | node l s d r il ir =>
    let p:=b+l.fine.size
    have ex : (node l s d r).intervals b=l.intervals b++⟨p,p+1⟩::r.intervals (p+1):=by
      simp [intervals,labelledCells,p]
    rw [ex]
    rcases lt_trichotomy y p with below|eq|above
    · obtain ⟨g,gm,hold⟩:=il b lo below;exact ⟨g,List.mem_append_left _ gm,hold⟩
    · exact ⟨_,List.mem_append_right _ List.mem_cons_self,by subst y;exact ⟨le_rfl,Nat.lt_succ_self _⟩⟩
    · have yh : y<p+1+r.fine.size:=by change y<b+(l.fine.size+1+r.fine.size) at hi;dsimp [p];omega
      obtain ⟨g,gm,hold⟩:=ir (p+1) above yh
      exact ⟨g,List.mem_append_right _ (List.mem_cons_of_mem _ gm),hold⟩

theorem interval_singleton_of_mark (F : Cut) (b : Nat) {g : Span} (gm : g∈F.intervals b)
    {v : Nat} (mark : v∈F.rankTop b) (hit : g.holds v) : g.hi=g.lo+1 := by
  induction F generalizing b with
  | empty | port => exact (not_mem_nil _ mark).elim
  | node l s d r il ir =>
    let p:=b+l.fine.size
    have ex : (node l s d r).intervals b=l.intervals b++⟨p,p+1⟩::r.intervals (p+1):=by
      simp [intervals,labelledCells,p]
    rw [ex] at gm
    obtain ⟨lo,hi⟩:=hit
    rcases List.mem_append.1 gm with left|gm
    · obtain ⟨z,zm,zg⟩:=List.mem_map.1 left
      have before:=(cell_bounds l b zm).2.2.2
      rw [zg] at before
      rcases mem_node_iff.1 mark with e|lm|rm
      · change v=b+l.fine.size at e;omega
      · exact il _ left lm
      · have after:=(r.fine.rankShape_mem _ _).1 ((r.rankTop_top _).retains rm);omega
    · rcases List.mem_cons.1 gm with rfl|right
      · rfl
      · obtain ⟨z,zm,zg⟩:=List.mem_map.1 right
        have after:=(cell_bounds r (p+1) zm).1
        rw [zg] at after
        rcases mem_node_iff.1 mark with e|lm|rm
        · change v=p at e;omega
        · have before:=(l.fine.rankShape_mem _ _).1 ((l.rankTop_top _).retains lm);dsimp [p] at after;omega
        · exact ir _ right rm

theorem color_on_interval (F : Cut) (b : Nat) {g : Span} (gm : g∈F.intervals b)
    (y : Nat) (hit : g.holds y) : color (keys (F.rankTop b)) y=color (keys (F.rankTop b)) g.lo := by
  let R:=keys (F.rankTop b)
  obtain ⟨lo,hi⟩:=hit
  by_cases one:g.hi=g.lo+1
  · have eq:y=g.lo:=by omega
    rw [eq]
  · have avoid (v : Nat) (vm : v∈R) : ¬g.holds v:=fun h=>one (interval_singleton_of_mark F b gm (keys_mem.1 vm) h)
    have yl : y∉R:=fun m=>avoid y m ⟨lo,hi⟩
    have gl : g.lo∉R:=fun m=>avoid g.lo m ⟨le_rfl,by omega⟩
    have eq:R.filter (·<y)=R.filter (·<g.lo):=by
      ext v;simp only [mem_filter]
      refine ⟨fun m=>⟨m.1,?_⟩,fun m=>⟨m.1,by omega⟩⟩
      by_contra! h
      exact avoid v m.1 ⟨h,lt_trans m.2 hi⟩
    change color R y=color R g.lo
    simp [color,prior,yl,gl,eq]

private theorem active_width (G : List Span) (row : List Nat) :
    (G.filter (fun g=>decide (rowHit g row=1))).length=contacts G row := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    have z:=rowHit_le_one g row
    by_cases hit:rowHit g row=1
    · simp [List.filter_cons,hit,contacts] at ih ⊢;omega
    · have no:rowHit g row=0:=by omega
      simp [List.filter_cons,no,contacts] at ih ⊢;omega

theorem color_card (F : Cut) (b : Nat) (row : List Nat)
    (range : ∀y∈row,b≤y ∧ y<b+F.fine.size) :
    (row.toFinset.image (color (keys (F.rankTop b)))).card≤contacts (F.intervals b) row := by
  let active:=(F.intervals b).filter (fun g=>decide (rowHit g row=1))
  let f:=color (keys (F.rankTop b))
  have sub:row.toFinset.image f⊆active.toFinset.image (fun g=>f g.lo):=by
    intro x xm
    obtain ⟨y,ym,rfl⟩:=mem_image.1 xm
    have ymem:=List.mem_toFinset.1 ym
    obtain ⟨g,gm,hold⟩:=cover_interval F b y (range y ymem).1 (range y ymem).2
    have gh:=rowHit_iff.2 ⟨y,ymem,hold⟩
    exact mem_image.2 ⟨g,List.mem_toFinset.2 (List.mem_filter.2 ⟨gm,by simpa using gh⟩),(color_on_interval F b gm y hold).symm⟩
  exact (card_le_card sub).trans (card_image_le.trans ((List.toFinset_card_le _).trans_eq (active_width _ _)))

def table (f : Nat→Nat) : List (Nat×List Nat) → Finset (Nat×Nat)
  | [] => ∅
  | (u,row)::rest => (row.toFinset.image (fun y=>(u,f y)))∪table f rest

theorem table_mem {f : Nat→Nat} {l : List (Nat×List Nat)} {u y : Nat} {row : List Nat}
    (inside : (u,row)∈l) (hit : y∈row) : (u,f y)∈table f l := by
  induction l with
  | nil => simp at inside
  | cons a rest ih =>
    obtain ⟨v,r⟩:=a
    rcases List.mem_cons.1 inside with eq|tail
    · cases eq;exact mem_union_left _ (mem_image_of_mem _ (List.mem_toFinset.2 hit))
    · exact mem_union_right _ (ih tail)

private theorem table_bill (f : Nat→Nat) (l : List (Nat×List Nat)) :
    (table f l).card≤(l.map (fun k=>(k.2.toFinset.image f).card)).sum := by
  induction l with
  | nil => simp [table]
  | cons a rest ih =>
    obtain ⟨u,row⟩:=a
    have eq:row.toFinset.image (fun y=>(u,f y))=(row.toFinset.image f).image (Prod.mk u):=by
      simp [image_image,Function.comp_def]
    simp only [table,eq,List.map_cons,List.sum_cons]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le ih)

def palette (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) :=
  table (color (keys (F.rankTop b))) (F.keptPivotRows C xs b)

theorem palette_le (F : Cut) (C : Ceilings) (xs : List Int) (b : Nat) (dim : xs.length=F.fine.size) :
    (F.palette C xs b).card≤F.pieceContacts C xs b := by
  have a:=table_bill (color (keys (F.rankTop b))) (F.keptPivotRows C xs b)
  have bound (k) (km:k∈F.keptPivotRows C xs b) : (k.2.toFinset.image (color (keys (F.rankTop b)))).card≤
      contacts (F.intervals b) k.2:=by
    apply color_card
    exact GenProjection.rows_ranks C _ _ b dim k.2 (actual_rows F C xs b (List.of_mem_zip km).2)
  have mid:=List.sum_le_sum bound
  have eq : ((F.keptPivotRows C xs b).map Prod.snd)=F.keptRows C xs b:=by
    apply List.map_snd_zip
    rw [requests_length,keptRows_length]
  change _≤((F.keptRows C xs b).map (contacts (F.intervals b))).sum
  rw [←eq,List.map_map]
  exact a.trans mid

end
end DequeSplit.Fringe.Cut
