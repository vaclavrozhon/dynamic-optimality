import Geometry.LookMoves
import Geometry.LookReservations
import Geometry.LookClock

namespace DequeLooks
open DequeHeights
def mass (l r : List Block) := (quotas l).sum+(quotas r).sum

private theorem next_move {ql qr op ops} (plan : Plan ql qr (op::ops)) (l r : List Block)
    (al : quotas l=ql) (ar : quotas r=qr) (s : Int) (k : Nat) (spare : ops.length+5≤k)
    (low : ∀x∈reals l r,x+(k:Int)≤s) (gl : Good l) (gr : Good r) :
    ∃ u v w, Move l r s op u v w ∧ Plan (quotas u) (quotas v) ops ∧
      w.length+mass l r≤5+mass u v := by
  have fresh : ∀x∈reals l r,x<s := fun x m=>by have := low x m; omega
  cases plan with
  | @pushL a b ops q tail =>
    have cap := tail.quota
    have qk : q+5≤k := by simp only [List.sum_cons] at cap; omega
    have run := birth_move l r s q gl gr (fun x m=>by have := low x m; omega)
    refine ⟨_,_,_,run,?_,?_⟩
    · change Plan (q::quotas l) (quotas r) _; rwa [al,ar]
    · simp [birthWord_length,mass,quotas]; omega
  | @pushR a b ops q tail =>
    have cap := tail.quota
    have qk : q+5≤k := by simp only [List.sum_cons] at cap; omega
    have run := birth_move r l s q gr gl (fun x m=>by
      rw [←reals_flip] at m; have := low x (List.mem_reverse.mp m); omega)
    refine ⟨_,_,_,run.flip,?_,?_⟩
    · change Plan (quotas l) (q::quotas r) _; rwa [al,ar]
    · simp [DequeTwoShore.flipDates,birthWord_length,mass,quotas]; omega
  | @popL a b ops tail =>
    cases l with
    | nil => cases al
    | cons x xs =>
      obtain ⟨xq,eq⟩ := List.cons.inj al
      obtain ⟨u,v,run,qu,qv⟩ := serve_move x xs r s gl gr fresh
      rw [xq] at run qu
      refine ⟨u,v,_,run,?_,?_⟩
      · rw [qu,qv,ar]; simpa [remaining,quotas,eq] using tail
      · unfold mass; rw [qu,qv]; simp [remaining,quotas,xq]
  | @popR a b ops tail =>
    cases r with
    | nil => cases ar
    | cons x xs =>
      obtain ⟨xq,eq⟩ := List.cons.inj ar
      obtain ⟨v,u,run,qv,qu⟩ := serve_move x xs l s gr gl (by simpa only [←reals_flip l (x::xs),List.mem_reverse] using fresh)
      rw [xq] at run qv
      refine ⟨u,v,_,run.flip,?_,?_⟩
      · rw [qu,qv,al]; simpa [remaining,quotas,eq] using tail
      · unfold mass; rw [qu,qv]; simp [remaining,quotas,xq,DequeTwoShore.flipDates]
  | @lookL a b ops q tail =>
    cases l with
    | nil => cases al
    | cons x xs =>
      obtain ⟨xq,eq⟩ := List.cons.inj al
      obtain ⟨u,v,run,qu,qv⟩ := serve_move x xs r s gl gr fresh
      rw [xq] at run qu
      refine ⟨u,v,_,run,?_,?_⟩
      · rw [qu,qv,ar]; simpa [remaining,quotas,eq] using tail
      · unfold mass; rw [qu,qv]; simp [remaining,quotas,xq]; omega
  | @lookR a b ops q tail =>
    cases r with
    | nil => cases ar
    | cons x xs =>
      obtain ⟨xq,eq⟩ := List.cons.inj ar
      obtain ⟨v,u,run,qv,qu⟩ := serve_move x xs l s gr gl (by simpa only [←reals_flip l (x::xs),List.mem_reverse] using fresh)
      rw [xq] at run qv
      refine ⟨u,v,_,run.flip,?_,?_⟩
      · rw [qu,qv,al]; simpa [remaining,quotas,eq] using tail
      · unfold mass; rw [qu,qv]; simp [remaining,quotas,xq,DequeTwoShore.flipDates]; omega

private theorem join_valid (w v : DequeHeights.Program) (xs : List Int)
    (f : DequeHeights.Fresh xs w) (g : DequeReduction.Legal xs w)
    (f' : DequeHeights.Fresh (heightRun xs w) v) (g' : DequeReduction.Legal (heightRun xs w) v) :
    DequeHeights.Fresh xs (w++v) ∧ DequeReduction.Legal xs (w++v) := by
  induction w generalizing xs with
  | nil => exact ⟨f',g'⟩
  | cons pair w ih =>
    obtain ⟨s,a⟩ := pair
    obtain ⟨a,b⟩ := ih _ f.2 g.2 f' g'
    exact ⟨⟨f.1,a⟩,⟨g.1,b⟩⟩

/-- The cost of each genuine true row is covered by distinct update rows.
The amortized length bound pays all initial and subsequently pushed proxies. -/
theorem compilePhase (p : Program) (l r : List Block) (k : Nat) (budget : p.length+5≤k)
    (gl : Good l) (gr : Good r) (room : Room k (reals l r) p)
    (plan : Plan (quotas l) (quotas r) (p.map Prod.snd)) :
    ∃ w : DequeHeights.Program, DequeHeights.Fresh (layout l r) w ∧
      DequeReduction.Legal (layout l r) w ∧ Cost (reals l r) p≤heightRunCost (layout l r) w ∧
      w.length+mass l r≤5*p.length := by
  induction p generalizing l r with
  | nil =>
    have m := plan.quota
    exact ⟨[],trivial,trivial,Nat.le_refl _,by simpa [mass] using m⟩
  | cons row ps ih =>
    obtain ⟨s,a⟩ := row
    have wide : ps.length+5≤k := by simp at budget; omega
    obtain ⟨u,v,part,mv,rest,amt⟩ :=
      next_move plan l r rfl rfl s k (by simpa using wide) room.1 gl gr
    have later : Room k (reals u v) ps := mv.trueStep ▸ room.2
    obtain ⟨w,fr,lg,fee,size⟩ := ih u v wide mv.left mv.right later rest
    have q := join_valid part w (layout l r) mv.fresh mv.legal (mv.exactState ▸ fr) (mv.exactState ▸ lg)
    refine ⟨part++w,q.1,q.2,?_,?_⟩
    · rw [(DequeTwoShore.run_append ..).2,mv.exactState]
      change price _ _ _ + Cost (step _ _ _) ps≤_
      rw [mv.trueStep]; exact Nat.add_le_add mv.paid fee
    · simp only [List.length_append,List.length_cons]; omega

end DequeLooks
