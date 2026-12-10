import Geometry.TraversalForkDelivery
import Geometry.TraversalSwitchGroups

/-! Two old adjacent nonsource hits whose next hits point inward return to
one actual interior query. Its opposite sides supply reciprocal sponsors.
All facts use the real two record scans with independently lowered cutoffs. -/
namespace DequeTraversal.Trace
variable {n : Nat} (A : Trace n)

theorem previous_height {s t y : Nat} (p : A.Previous s t y) :
    A.before t y=stamp s := by
  rw [A.unhit_constant (show s+1≤t by have := p.2.2.1;omega)
    (fun v lo hi=>p.2.2.2 v (by omega) hi),A.stamp_of_hit p.1]

/-- The first of two inward arrivals cannot precede the other. -/
theorem inward_same_date {s u v x y : Nat} (old : A.Adjacent s x y)
    (first : A.Previous s u x) (second : A.Previous s v y)
    (toRight : x<A.src u) (toLeft : A.src v<y) : u=v := by
  have order:=old.ordered
  have lu:=A.old_stamp old.last first.2.2.1
  have lv:=A.old_stamp old.first second.2.2.1
  have upper : A.src u≤y := by
    by_cases ok : A.src u≤y
    · exact ok
    · have bad:=A.hit_strict_interior first.2.1 (z:=y) (by omega) (by omega)
      rw [A.previous_height first] at bad;omega
  have lower : x≤A.src v := by
    by_cases ok : x≤A.src v
    · exact ok
    · have bad:=A.hit_strict_interior second.2.1 (z:=x) (by omega) (by omega)
      rw [A.previous_height second] at bad;omega
  rcases Nat.lt_trichotomy u v with lt|eq|gt
  · have absent:=second.2.2.2 u first.2.2.1 lt
    have g:=A.corridor old first.2.2.1 (Nat.le_of_lt first.2.1.1)
      (fun w lo hi=>second.2.2.2 w lo (by omega))
    exact False.elim (absent (A.gap_pivot_hits g first.2.1.1 toRight upper))
  · exact eq
  · have absent:=first.2.2.2 v second.2.2.1 gt
    have g:=A.corridor old second.2.2.1 (Nat.le_of_lt second.2.1.1) second.2.2.2
    have live:=A.live_mono (A.hit_live first.2.1) (Nat.le_of_lt gt)
    have differ : A.src v≠x :=(A.hit_live first.2.1).2 v gt
    have xx : x<A.src v := by omega
    have height : A.before v x=stamp s := by
      rw [A.unhit_constant (show s+1≤v by have :=second.2.2.1;omega)
        (fun w lo hi=>first.2.2.2 w (by omega) (by omega)),A.stamp_of_hit first.1]
    apply False.elim;apply absent;apply A.fresh_left second.2.1.1 xx
    · intro w lo hi
      by_cases same:w=x
      · exact same ▸ live
      · exact g.live w (by omega) (by omega)
    · intro w lo hi;rw [height];exact g.low w lo (by omega)

/-- Both successor weights in a physical inward junction use the opposite
endpoint. At least one of those two return sites changes direction. -/
theorem inward_reciprocal {s u v x y : Nat} (old : A.Adjacent s x y)
    (first : A.Previous s u x) (second : A.Previous s v y)
    (toRight : x<A.src u) (toLeft : A.src v<y) :
    u=v ∧ x<A.src u ∧ A.src u<y ∧
    A.sponsor false u x=y ∧ A.sponsor true u y=x ∧
    A.ForkKey (A.src u) ∧ (A.Changed u x ∨ A.Changed u y) := by
  have eq:=A.inward_same_date old first second toRight toLeft
  subst v
  have left:=A.sponsor_delivers_left old first.2.2.1 first.2.2.2 first.2.1 toRight
  have right:=A.sponsor_delivers_right old second.2.2.1 second.2.2.2 second.2.1 toLeft
  refine ⟨rfl,toRight,toLeft,left,right,⟨u,first.2.1.1,rfl,?_,?_⟩,?_⟩
  · intro minimum;have b:=minimum x (A.hit_reach first.2.1);omega
  · intro maximum;have b:=maximum y (A.hit_reach second.2.1);omega
  · rcases old.exterior with l|r
    · exact Or.inl ⟨s,first,Or.inl ⟨l,toRight⟩⟩
    · exact Or.inr ⟨s,second,Or.inr ⟨toLeft,r⟩⟩

end DequeTraversal.Trace
