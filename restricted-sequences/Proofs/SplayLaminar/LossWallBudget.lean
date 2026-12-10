import SplayLaminar.LossRecontact
import SplayTraversal.LossClock

namespace SplayLaminar.Preorder.Execution
open BinaryTree SplayTree SplayOrdinary SplayTraversal.Physical Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable (H:Execution)

def walls (j:Fin H.dates): Finset (Fin H.dates):=
  univ.filter (fun i=>i<j ∧ (H.WallBelow i j ∨ H.WallAbove i j))

def stamps (j:Fin H.dates):Date.Height:=Transfer.heights H.initial H.word j.castSucc
def strictMarks (j:Fin H.dates):Finset Nat:=Date.marks (H.stamps j) (H.atDate j.val).state (H.word j)
def winMarks (j:Fin H.dates):Finset Nat:=(H.strictMarks j).filter
  (fun y=>¬H.old j.val y ∧ ∃i:Fin H.dates,H.Recontact i j y ∧ ¬H.Lost i y)

theorem two_walls (j:Fin H.dates) : (H.walls j).card ≤ 2:=by
  let lo:=univ.filter (fun i:Fin H.dates=>i<j ∧ H.WallBelow i j)
  let hi:=univ.filter (fun i:Fin H.dates=>i<j ∧ H.WallAbove i j)
  have unique {i k:Fin H.dates} (eq:H.word i=H.word k) : i=k:=
    Fin.ext (H.row_injective i.isLt k.isLt eq)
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
  have first:=next.first
  change y∈visited (H.atDate i.val).state (H.word i) at first
  rw [H.state_agrees i] at first
  refine Transfer.last_stamp _ _ first j.castSucc next.lt ?_
  intro k ik kj
  rw [←H.state_agrees]
  exact next.missed k ik kj

variable (H)
theorem four_winner_marks (j:Fin H.dates) : (H.winMarks j).card ≤ 4:=by
  let c:=Date.rayCode (H.stamps j) (H.word j)
  let wallTimes:=(H.walls j).image (fun i:Fin H.dates=>((i.val+1:Nat):Int))
  let target:=wallTimes ×ˢ (univ:Finset Bool)
  have inj : Set.InjOn c (H.winMarks j : Set Nat):=by
    intro y ym z zm eq
    have ys:Date.Strict (H.stamps j) (H.atDate j.val).state (H.word j) y:=
      (mem_filter.1 (mem_filter.1 ym).1).2
    have zs:Date.Strict (H.stamps j) (H.atDate j.val).state (H.word j) z:=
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
end SplayLaminar.Preorder.Execution
#print axioms SplayLaminar.Preorder.Execution.four_winner_marks
