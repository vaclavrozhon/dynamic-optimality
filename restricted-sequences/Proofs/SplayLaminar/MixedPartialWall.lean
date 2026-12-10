import SplayLaminar.MixedPartialReceipt
import SplayLaminar.MixedSparseAncestry

/-! A winning active recontact has the preceding date of one of two
neighboring past requests. There are at most four strict winning marks per row. -/
namespace SplayLaminar.Mixed.PartialExecution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (E:PartialExecution)

def WallBelow (i j:Fin E.dates) : Prop :=
  E.word i < E.word j ∧ ∀k:Fin E.dates,k<j → E.word i < E.word k → E.word k < E.word j → False

def WallAbove (i j:Fin E.dates) : Prop :=
  E.word j < E.word i ∧ ∀k:Fin E.dates,k<j → E.word j < E.word k → E.word k < E.word i → False

variable {E}
theorem Recontact.donor_active {i j : Fin E.dates} {y : Nat}
    (nx : E.Recontact i j y) (inside : E.Active j y) : E.Active i y := by
  have sub := E.skeleton.ancestor_of_hull_hit E.initial E.initialBST E.contains nx.lt nx.first inside.1 inside.2
  exact ⟨(E.skeleton.subtree_bounds i (sub.key_mem (E.skeleton.lo_mem j))).1.trans inside.1,
    inside.2.trans (E.skeleton.subtree_bounds i (sub.key_mem (E.skeleton.hi_mem j))).2⟩

/-- An active target last won on a wall of its current component. -/
theorem Recontact.winner_wall {i j:Fin E.dates} {y:Nat} (nx:E.Recontact i j y)
    (inside:E.Active j y) (winner:¬E.Lost i y) : E.WallBelow i j ∨ E.WallAbove i j := by
  have ancestor := E.skeleton.ancestor_of_hull_hit E.initial E.initialBST E.contains nx.lt nx.first inside.1 inside.2
  have ij := E.skeleton.subtree_in_component i (ancestor.key_mem (SplayLaminar.Preorder.request_key _))
  have active := E.active_component inside
  have neq := E.skeleton.word_injective.ne nx.lt.ne
  have ne:y≠E.word i := by
    intro eq
    subst y
    rcases lt_or_gt_of_ne neq with lo|hi
    · exact (lt_irrefl _) (active.1 i nx.lt lo)
    · exact (lt_irrefl _) (active.2 i nx.lt hi)
  obtain ⟨l,r,sub,left,right⟩:=Transfer.winner_interval (seq_bst E.initialBST _ _)
    (seq_member (E.present i) _ _) nx.first ne winner
  obtain ⟨past,_⟩:=nx.frozen sub
  rcases lt_or_gt_of_ne neq with low|high
  · left;refine ⟨low,?_⟩
    intro k kj ik kJ
    rcases lt_trichotomy k i with prior|rfl|later
    · exact (not_lt_of_ge (ij.2 k prior ik).le kJ)
    · omega
    · by_cases ky:E.word k ≤ y
      · exact past k later kj (left _ (seq_member (E.present k) _ _) ik ky)
      · have := active.1 k kj kJ;omega
  · right;refine ⟨high,?_⟩
    intro k kj jk ki
    rcases lt_trichotomy k i with prior|rfl|later
    · exact (not_lt_of_ge (ij.1 k prior ki).le jk)
    · omega
    · by_cases yk:y ≤ E.word k
      · exact past k later kj (right _ (seq_member (E.present k) _ _) yk ki)
      · have := active.2 k kj jk;omega

variable (H:PartialExecution)
def walls (j:Fin H.dates): Finset (Fin H.dates):=
  univ.filter (fun i=>i<j ∧ (H.WallBelow i j ∨ H.WallAbove i j))

def stamps (j:Fin H.dates):Date.Height:=Transfer.heights H.initial H.word j.castSucc
def strictMarks (j:Fin H.dates):Finset Nat:=Date.marks (H.stamps j) (H.queryState j) (H.word j)
def winMarks (j:Fin H.dates):Finset Nat:=(H.strictMarks j).filter
  (fun y=>H.Active j y ∧ ∃i:Fin H.dates,H.Recontact i j y ∧ ¬H.Lost i y)

theorem two_walls (j:Fin H.dates) : (H.walls j).card ≤ 2:=by
  let lo:=univ.filter (fun i:Fin H.dates=>i<j ∧ H.WallBelow i j)
  let hi:=univ.filter (fun i:Fin H.dates=>i<j ∧ H.WallAbove i j)
  have unique {i k:Fin H.dates} (eq:H.word i=H.word k) : i=k:=
    H.skeleton.word_injective eq
  have lc:lo.card ≤ 1:=by
    apply card_le_one.2
    intro i im k km
    obtain ⟨ij,below,wall⟩:=(mem_filter.1 im).2
    obtain ⟨kj,low,boundary⟩:=(mem_filter.1 km).2
    apply unique
    rcases lt_trichotomy (H.word i) (H.word k) with less|eq|more
    · exact (wall k kj less low).elim
    · exact eq
    · exact (boundary i ij more below).elim
  have hc:hi.card ≤ 1:=by
    apply card_le_one.2
    intro i im k km
    obtain ⟨ij,above,wall⟩:=(mem_filter.1 im).2
    obtain ⟨kj,high,boundary⟩:=(mem_filter.1 km).2
    apply unique
    rcases lt_trichotomy (H.word i) (H.word k) with less|eq|more
    · exact (boundary i ij above less).elim
    · exact eq
    · exact (wall k kj high more).elim
  have sub:H.walls j ⊆ lo∪hi:=by
    intro i im
    obtain ⟨p,ij,which⟩:=mem_filter.1 im
    rcases which with below|above
    · exact mem_union_left _ (mem_filter.2 ⟨p,ij,below⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨p,ij,above⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (by omega))

variable {H}
theorem Recontact.stamp {i j:Fin H.dates} {y:Nat} (next:H.Recontact i j y) :
    H.stamps j y=(i.val+1:Nat):=by
  exact Transfer.last_stamp H.initial H.word next.first j.castSucc next.lt next.missed

variable (H)
theorem four_winner_marks (j:Fin H.dates) : (H.winMarks j).card ≤ 4:=by
  let c:=Date.rayCode (H.stamps j) (H.word j)
  let wallTimes:=(H.walls j).image (fun i:Fin H.dates=>((i.val+1:Nat):Int))
  let target:=wallTimes ×ˢ (univ:Finset Bool)
  have inj : Set.InjOn c (H.winMarks j : Set Nat):=by
    intro y ym z zm eq
    have ys:Date.Strict (H.stamps j) (H.queryState j) (H.word j) y:=
      (mem_filter.1 (mem_filter.1 ym).1).2
    have zs:Date.Strict (H.stamps j) (H.queryState j) (H.word j) z:=
      (mem_filter.1 (mem_filter.1 zm).1).2
    have dates:=congrArg Prod.fst eq
    change H.stamps j y=H.stamps j z at dates
    have dirs:=congrArg Prod.snd eq
    have side:(y<H.word j ↔ z<H.word j):=by simpa [c,Date.rayCode] using dirs
    by_contra dif
    by_cases close:min (H.word j) y ≤ z ∧ z ≤ max (H.word j) y
    · have:=ys.2 z zs.1 (Ne.symm dif) close.1 close.2;omega
    · have:=zs.2 y ys.1 dif (by omega) (by omega);omega
  have image:∀y∈H.winMarks j,c y∈target:=by
    intro y ym
    obtain ⟨_,fresh,i,next,won⟩:=mem_filter.1 ym
    have wall:i∈H.walls j:=mem_filter.2 ⟨mem_univ _,next.lt,next.winner_wall fresh won⟩
    exact mem_product.2 ⟨mem_image.2 ⟨i,wall,next.stamp.symm⟩,mem_univ _⟩
  have bill:=card_le_card_of_injOn c image inj
  have small:wallTimes.card ≤ 2:=card_image_le.trans (H.two_walls j)
  simpa only [target,card_product,card_univ,Fintype.card_bool] using
    bill.trans (show target.card ≤ 4 from by simp [target];omega)

end
end SplayLaminar.Mixed.PartialExecution
#print axioms SplayLaminar.Mixed.PartialExecution.four_winner_marks
