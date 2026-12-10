import Geometry.LookBlocks

namespace DequeLooks
open DequeHeights
def quotas (bs : List Block) := bs.map Block.qty

/-- A real departure has no copies left. A query with q+1 copies leaves q. -/
def remaining (q : Nat) (tail : List Nat) : List Nat :=
  match q with | 0 => tail | q+1 => q::tail

def service (q : Nat) : Action :=
  match q with | 0 => .popL | _+1 => .lookL

private def keep (b : Block) (t : Int) (bs : List Block) :=
  match b.qty with
  | 0 => bs
  | q+1 => {b with qty:=q,val:=t}::bs

private theorem keep_quotas (b : Block) (s : Int) (l : List Block) :
    quotas (keep b s l)=remaining b.qty (quotas l) := by
  cases b with | mk h d q => cases q <;> rfl

private theorem skip_source_aux (s d v : Int) (q : Nat) (tail : List Int) (low : d<v) :
    scan s (List.replicate (q+1) d++v::tail)=s::(List.replicate q d++s::scanFrom s v tail) := by
  simp only [List.replicate_succ,List.cons_append,scan]
  have skip : ∀n : Nat, scanFrom s d (List.replicate n d++v::tail)=
      List.replicate n d++s::scanFrom s v tail := by
    intro n
    induction n with
    | zero => simp [scanFrom,low]
    | succ n ih => simpa [List.replicate_succ,scanFrom] using ih
  exact congrArg _ (skip q)

theorem layout_low {l r : List Block} {s : Int} (gl : Good l) (gr : Good r)
    (cap : ∀v∈reals l r,v<s) : ∀h∈layout l r,h<s := by
  intro h hm
  rcases List.mem_append.mp hm with ll | rr
  · apply front_cap l s gl _ _ ll
    intro b bm
    exact cap _ (List.mem_append_left _ (List.mem_map.mpr ⟨b,bm,rfl⟩))
  · apply front_cap r s gr _ _ (List.mem_reverse.mp rr)
    intro b bm
    exact cap _ (List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨b,bm,rfl⟩)))

theorem left_service (b : Block) (l r : List Block) (t : Int) (left : Good (b::l)) (right : Good r)
    (fresh : ∀h∈reals (b::l) r,h<t) :
    ∃ l' r', Good l' ∧ Good r' ∧ quotas l'=remaining b.qty (quotas l) ∧ quotas r'=quotas r ∧
      heightStep t .popL (layout (b::l) r)=layout l' r' ∧
      step t (service b.qty) (reals (b::l) r)=reals l' r' ∧
      price t (service b.qty) (reals (b::l) r)≤heightCost t .popL (layout (b::l) r) := by
  let u := paintedFrom t b.val l
  let v := (paintedFrom t (through b.val l) r.reverse).reverse
  have cap : b.val<t := fresh _ (by simp [reals,vals])
  have lu : Lift l u := painted_lift _ _ _ (by
    intro a am; apply Int.le_of_lt (fresh _ _)
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,am,rfl⟩)))
  have rv : Lift r v := by
    have rev := (painted_lift t (through b.val l) r.reverse (by
      intro a am; apply Int.le_of_lt (fresh _ _)
      exact List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨a,List.mem_reverse.mp am,rfl⟩)))).rev
    simpa [v] using rev
  have gnew : Good (keep b t u) := by
    have gu : Good u := lu.good left.2.2
    cases h : b.qty with
    | zero => simpa [keep,h] using gu
    | succ q =>
      rw [keep,h]
      refine ⟨by have := left.1; dsimp only; omega,?_,gu⟩
      intro a am
      have ml : a.low∈l.map Block.low := lu.lows ▸ List.mem_map.mpr ⟨a,am,rfl⟩
      obtain ⟨o,om,eq⟩ := List.mem_map.mp ml
      have := left.2.1 o om; dsimp only; omega
  have rest := project_rest (l:=l) (r:=r) t b.val (fun z hz=>Int.le_of_lt (left.2.1 z hz)) right
  change scanFrom t b.val (layout l r)=layout u v ∧ scanFrom t b.val (reals l r)=reals u v at rest
  refine ⟨keep b t u,v,gnew,rv.good right,(keep_quotas ..).trans (by rw [show quotas u=quotas l from lu.quotas.symm]),
    rv.quotas.symm,?_,?_,?_⟩
  · have start : layout (b::l) r=List.replicate b.qty b.low++b.val::layout l r := by simp [layout,front,List.append_assoc]
    rw [heightStep,start]
    cases eq : b.qty with
    | zero => simpa [keep,eq,scan] using rest.1
    | succ q =>
      rw [skip_source_aux _ _ _ _ _ left.1,rest.1]
      simp [keep,eq,layout,front,List.append_assoc]
  · have start : reals (b::l) r=b.val::reals l r := rfl
    rw [start]
    cases eq : b.qty with
    | zero => simpa [keep,eq,service,step,scan] using rest.2
    | succ q => simpa [keep,eq,service,step,scan,reals,vals] using congrArg (List.cons t) rest.2
  · have start : layout (b::l) r=List.replicate b.qty b.low++b.val::layout l r := by simp [layout,front,List.append_assoc]
    have original : reals (b::l) r=b.val::reals l r := rfl
    have bound := (real_sub u v).count_le t
    cases eq : b.qty with
    | zero =>
      simp [service,price,heightCost,original,start,eq,scan,rest]
      exact bound
    | succ q =>
      simp only [service,price,heightCost,original,start,eq]
      rw [skip_source_aux _ _ _ _ _ left.1]
      simp [scan,rest,List.count_append]; omega

end DequeLooks
