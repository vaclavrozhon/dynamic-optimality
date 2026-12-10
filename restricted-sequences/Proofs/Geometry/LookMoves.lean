import Geometry.LookService

namespace DequeLooks
open DequeHeights DequeReduction DequeTwoShore

def mirrorAction : Action → Action
  | .pushL => .pushR | .pushR => .pushL
  | .popL => .popR | .popR => .popL
  | .lookL => .lookR | .lookR => .lookL

private theorem look_flip (s : Int) (a : Action) (xs : List Int) :
    step s (mirrorAction a) xs.reverse=(step s a xs).reverse ∧
    price s (mirrorAction a) xs.reverse=price s a xs := by
  cases a <;> simp [mirrorAction,step,price]

private theorem pure_flip_price (s : Int) (a : Operation) (xs : List Int) :
    heightCost s (DequeTwoShore.flip a) xs.reverse=heightCost s a xs := by
  cases a <;> simp [DequeTwoShore.flip,heightCost]

private theorem pure_flip (p : DequeHeights.Program) (xs : List Int) :
    heightRunCost xs.reverse (flipDates p)=heightRunCost xs p ∧
    (DequeReduction.Legal xs p → DequeReduction.Legal xs.reverse (flipDates p)) := by
  induction p generalizing xs with
  | nil => exact ⟨rfl,fun _=>trivial⟩
  | cons row p ih =>
    obtain ⟨t,a⟩ := row
    obtain ⟨ct,ok⟩ := ih (heightStep t a xs)
    constructor
    · change heightCost _ (DequeTwoShore.flip a) xs.reverse+heightRunCost (heightStep _ (DequeTwoShore.flip a) _) _=_
      rw [pure_flip_price,flip_step]; exact congrArg (Nat.add (heightCost t a xs)) ct
    · intro lg
      refine ⟨?_,?_⟩
      · have legal := lg.1
        cases a <;> simp_all [DequeTwoShore.flip,LegalOp]
      · change DequeReduction.Legal (heightStep _ (DequeTwoShore.flip a) _) _
        rw [flip_step]; exact ok lg.2

structure Move (l r : List Block) (s : Int) (a : Action) (u v : List Block)
    (w : DequeHeights.Program) : Prop where
  left : Good u
  right : Good v
  trueStep : step s a (reals l r)=reals u v
  exactState : heightRun (layout l r) w=layout u v
  fresh : DequeHeights.Fresh (layout l r) w
  legal : DequeReduction.Legal (layout l r) w
  paid : price s a (reals l r)≤heightRunCost (layout l r) w

theorem Move.flip {l r s a u v w} (m : Move l r s a u v w) :
    Move r l s (mirrorAction a) v u (flipDates w) := by
  obtain ⟨step,price⟩ := look_flip s a (reals l r)
  obtain ⟨ct,lg⟩ := pure_flip w (layout l r)
  rw [reals_flip,m.trueStep,reals_flip] at step
  rw [reals_flip] at price
  rw [layout_flip] at ct lg
  refine ⟨m.right,m.left,step,?_,?_,lg m.legal,price ▸ ct ▸ m.paid⟩
  · rw [←layout_flip,flip_run,m.exactState,layout_flip]
  · rw [←layout_flip]; exact flip_fresh _ _ m.fresh

theorem serve_move (b : Block) (l r : List Block) (t : Int) (gl : Good (b::l)) (gr : Good r)
    (fresh : ∀h∈reals (b::l) r,h<t) :
    ∃ u v, Move (b::l) r t (service b.qty) u v [(t,.popL)] ∧
      quotas u=remaining b.qty (quotas l) ∧ quotas v=quotas r := by
  obtain ⟨u,v,x,y,qa,qb,st,tr,ct⟩ := left_service b l r t gl gr fresh
  have ne : layout (b::l) r≠[] := by
    intro e
    have member := (real_sub (b::l) r).subset (show b.val∈reals (b::l) r from by simp [reals,vals])
    rw [e] at member; contradiction
  exact ⟨u,v,⟨x,y,tr,st,⟨layout_low gl gr fresh,trivial⟩,⟨ne,trivial⟩,
    by simpa [heightRunCost] using ct⟩,qa,qb⟩

def birthWord (s : Int) (q : Nat) : DequeHeights.Program := schedule (s-(q:Int)-5) (proxyBirth q)

theorem birthWord_length (s : Int) (q : Nat) : (birthWord s q).length=q+5 := by
  simp [birthWord,schedule_length,proxyBirth_length]

theorem birth_move (l r : List Block) (s : Int) (q : Nat) (gl : Good l) (gr : Good r)
    (room : ∀x∈reals l r, x+(q:Int)+5≤s) :
    Move l r s .pushL (⟨s,s-1,q⟩::l) r (birthWord s q) := by
  let a := s-(q:Int)-5
  have cap : ∀x∈layout l r,x≤a := by
    have all : ∀v∈reals l r,v<a+1 := fun v m=>by have := room v m; dsimp [a]; omega
    intro x m; have := layout_low gl gr all x m; omega
  have ready : Good (⟨s,s-1,q⟩::l) := by
    refine ⟨by change s-1<s; omega,?_,gl⟩
    intro z zm
    have own := gl.self_low z zm
    have := room z.val (List.mem_append_left _ (List.mem_map.mpr ⟨z,zm,rfl⟩))
    dsimp only; omega
  refine ⟨ready,gr,rfl,?_,schedule_fresh _ _ _ cap,proxyBirth_legal ..,proxyBirth_paid ..⟩
  change heightRun _ (schedule a _) = _
  rw [proxyBirth_state _ _ _ cap]
  have h1 : a+(q:Int)+4=s-1 := by dsimp [a]; omega
  have h2 : a+(q:Int)+5=s := by dsimp [a]; omega
  simp [layout,front,List.append_assoc,h1,h2]

end DequeLooks
