import SplayTraversal.FringeSpectrum
import SplayTraversal.FringeEpoch

namespace SplayTraversal.Fringe
open DequeSplay.RightCompiler

def cell (f : Nat→Nat) (m : Matching) (c : Nat) := colored (pcolor f) c (tape m)
def holding (f : Nat→Nat) (C A B : Finset Nat) := ∑c∈C,(credit (fiber f c A).card+credit (fiber f c B).card)

/-- A one-row finite certificate in terms of actual visible, bad, marked-single
and endpoint names. No numerical bound on the active rows is assumed. -/
structure ColorBudget (f : Nat→Nat) (m : Matching) where
  pre : Finset Nat
  post : Finset Nat
  badPre : Finset Nat
  badPost : Finset Nat
  ends : Finset Nat
  good : Finset Nat
  packed : Nonempty (Packing (pcolor f) (tape m))
  shrink : post⊆pre
  growth : ∀c,(fiber f c badPost).card≤(fiber f c badPre).card+(fiber f c ends).card
  full : ∀c∈colors f (contacts m),(cell f m c).length≤(fiber f c pre).card
  depleted : ∀c∈colors f (contacts m),c∉ends.image f → fiber f c badPost=∅
  survive : ∀c∈colors f (contacts m),c∉ends.image f → (fiber f c post).card≤winCount (cell f m c)+singleCount (cell f m c)
  single_pay : ∀c∈colors f (contacts m),(fiber f c badPre).card=0 → singleCount (cell f m c)≠0 → c∈good.image f

namespace ColorBudget
variable {f : Nat→Nat} {m : Matching}

def nonstall (_D : ColorBudget f m) := (colors f (contacts m)).filter (fun c=>!(stalled (cell f m c)))

def tick (X : Finset Nat) (c : Nat) : Nat := if c∈X then 1 else 0

theorem tick_card (X C : Finset Nat) : (∑c∈C,tick X c)≤X.card := by
  classical
  simp only [tick,Finset.sum_boole]
  exact Finset.card_le_card (by intro a h; exact (Finset.mem_filter.mp h).2)

theorem tick_eq (X C : Finset Nat) (sub : X⊆C) : (∑c∈C,tick X c)=X.card := by
  classical
  simp only [tick,Finset.sum_boole]
  have same : C.filter (fun c=>c∈X)=X := by
    ext a; simp only [Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨sub h,h⟩⟩
  rw [same]; simp

theorem one_color (D : ColorBudget f m) (c : Nat) :
    tick D.nonstall c + (credit (fiber f c D.post).card + credit (fiber f c D.badPost).card) ≤
      (credit (fiber f c D.pre).card + credit (fiber f c D.badPre).card)+
      tick (D.ends.image f) c+tick (D.good.image f) c+(fiber f c D.ends).card := by
  classical
  have props : fiber f c D.post⊆fiber f c D.pre := fun y h=>mem_fiber.mpr ⟨D.shrink (mem_fiber.mp h).1,(mem_fiber.mp h).2⟩
  have basic:=credit_mono (Finset.card_le_card props)
  have bad:=(credit_mono (D.growth c)).trans (credit_increase _ _)
  by_cases state:c∈D.nonstall
  · obtain ⟨active,s⟩:=Finset.mem_filter.mp state
    have notSt:stalled (cell f m c)=false := by simpa using s
    by_cases edge:c∈D.ends.image f
    · simp only [tick,state,edge,↓reduceIte]; split <;> omega
    · have clear:=D.depleted c active edge
      have empty:credit (fiber f c D.badPost).card=0 := by simp [clear,credit]
      by_cases dirty:(fiber f c D.badPre).card=0
      · by_cases singles:singleCount (cell f m c)=0
        · have hits:cell f m c≠[] := by
            obtain ⟨y,ym,eq⟩:=Finset.mem_image.mp active
            have mem:y∈(tape m).map Prod.fst := by rw [tape_keys]; exact List.mem_toFinset.mp ym
            obtain ⟨t,tm,te⟩:=List.mem_map.mp mem
            exact List.ne_nil_of_mem (mem_colored.mpr ⟨tm,show pcolor f t=c from (congrArg f te).trans eq⟩)
          obtain ⟨p,s,part⟩ : (cell f m c).IsInfix (tape m) := by
            obtain ⟨packing⟩:=D.packed
            have cid:c∈packing.ids := by
              obtain ⟨y,ym,eq⟩:=Finset.mem_image.mp active
              rw [packing.support]
              have mem:y∈(tape m).map Prod.fst := by rw [tape_keys]; exact List.mem_toFinset.mp ym
              obtain ⟨t,tm,te⟩:=List.mem_map.mp mem
              exact ⟨t,tm,(congrArg f te).trans eq⟩
            obtain ⟨below,above,eq⟩:=List.append_of_mem cid
            refine ⟨(below.map (fun j=>cell f m j)).flatten,(above.map (fun j=>cell f m j)).flatten,?_⟩
            have law:=packing.content
            rw [eq] at law
            simpa [cell,List.append_assoc] using law
          have released:=nonstalled_releases m p (cell f m c) s (by simpa [List.append_assoc] using part.symm) notSt hits singles
          have survive:=D.survive c active edge
          rw [singles,Nat.add_zero] at survive
          have cpost:=credit_mono survive
          have cpre:=credit_mono (D.full c active)
          simp only [tick,state,edge,↓reduceIte,empty,add_zero]; split <;> omega
        · have fee:=D.single_pay c active dirty singles
          simp only [tick,state,edge,fee,↓reduceIte,empty,add_zero]; omega
      · have extra:0<credit (fiber f c D.badPre).card:=by simp [credit,dirty]
        simp only [tick,state,edge,↓reduceIte,empty,add_zero]; split <;> omega
  · simp only [tick,state,↓reduceIte,zero_add]; split <;> split <;> omega

theorem total (D : ColorBudget f m) (C : Finset Nat) (cover : colors f (contacts m)⊆C) :
    (colors f (contacts m)).card+2*holding f C D.post D.badPost≤
      2*holding f C D.pre D.badPre+2*(D.ends.card+D.good.card+D.ends.card)+
        (if contacts m=[] then 0 else 1) := by
  have one:=Finset.sum_le_sum (s:=C) (fun c _=>D.one_color c)
  have edge:=tick_card (D.ends.image f) C
  have marked:=tick_card (D.good.image f) C
  have masses:=sparse_fibers f C D.ends
  have eq:=tick_eq D.nonstall C ((Finset.filter_subset ..).trans cover)
  have eNames:=Finset.card_image_le (s:=D.ends) (f:=f)
  have gNames:=Finset.card_image_le (s:=D.good) (f:=f)
  have markedCount:=color_stalls f m D.packed
  change _≤2*D.nonstall.card+_ at markedCount
  simp only [Finset.sum_add_distrib] at one
  unfold holding
  simp only [Finset.sum_add_distrib]
  omega

end ColorBudget
#print axioms ColorBudget.total
end SplayTraversal.Fringe
