import SplayTraversal.GapHolders

namespace SplayTraversal.Physical.GapHolder
open SplayTree BinaryTree SplayTraversal.Fringe Finset Classical
noncomputable section

def lastLow (x : Nat) (p : Option Nat) : List Nat → Option Nat
  | [] => p
  | a::xs => lastLow x (if a<x then some a else p) xs

def lastHigh (x : Nat) (p : Option Nat) : List Nat → Option Nat
  | [] => p
  | a::xs => lastHigh x (if x<a then some a else none) xs

theorem prefix_prior (x : Nat) (p : Option Nat) (l : List Nat) (y : Nat) (r : List Nat) :
    (y,lastLow x p l)∈prior x p (l++y::r) := by
  induction l generalizing p with
  | nil => exact List.mem_cons_self
  | cons z zs ih => exact List.mem_cons_of_mem _ (ih _)

theorem ends_suffix (x : Nat) (p v : Option Nat) (l r : List Nat) :
    (endsAt x (lastLow x p l) (lastHigh x v l) r).Sublist (endsAt x p v (l++r)) := by
  induction l generalizing p v with
  | nil => rfl
  | cons a xs ih =>
    by_cases low:a<x
    · simp only [lastLow,lastHigh,List.cons_append,endsAt,ite_eq_left low,ite_eq_right low.not_gt]
      exact (ih (some a) none).trans (List.sublist_append_right ..)
    · simp only [lastLow,lastHigh,List.cons_append,endsAt,ite_eq_right low]
      exact ih _ _

theorem closing_site {T : BinaryTree Nat} (bst : T.IsBST) (x y a : Nat)
    (high : x<y) (low : a<x) (l r : List Nat) (order : visited T x=l++y::a::r) :
    ⟨whereLower y none T,y,a⟩∈endsAt x none none (visited T x) := by
  have own := actual bst x none (order ▸ prefix_prior x none l y (a::r))
  rw [own,order]
  apply (ends_suffix x none none l (y::a::r)).subset
  simp [endsAt,high,low,high.not_gt]

def next (y : Nat) : List Nat → Option Nat
  | [] => none
  | a::as => if a=y then as.head? else next y as

private theorem at_next {l r : List Nat} {a y : Nat} (nd : (l++a::y::r).Nodup) :
    next a (l++a::y::r)=some y := by
  induction l with
  | nil => simp [next]
  | cons z l ih =>
    have data := List.nodup_cons.mp nd
    have ne : z≠a := by rintro rfl; exact data.1 (List.mem_append_right _ List.mem_cons_self)
    simp only [List.cons_append,next,ite_eq_right ne]
    exact ih data.2

theorem opening_site {T : BinaryTree Nat} (bst : T.IsBST) (x y a : Nat)
    (low : a<x) (l r : List Nat) (order : visited T x=l++a::y::r) :
    whereLower y none T=some a ∧ next a (visited T x)=some y := by
  have pos := prefix_prior x none (l++[a]) y r
  rw [List.append_assoc] at pos
  have mem : (y,lastLow x none (l++[a]))∈prior x none (visited T x) := by
    rw [order]; exact pos
  have last (u : Option Nat) (p : List Nat) : lastLow x u (p++[a])=some a := by
    induction p generalizing u with
    | nil => simp [lastLow,low]
    | cons k ks ih => exact ih _
  have own := actual bst x none mem
  rw [last] at own
  exact ⟨own,order ▸ at_next (order ▸ visited_nodup x bst)⟩

private theorem same_owner {L : List Closing} (nd : (L.map Closing.owner).Nodup)
    {a b : Closing} (am : a∈L) (bm : b∈L) (eq : a.owner=b.owner) : a=b := by
  induction L with
  | nil => simp at am
  | cons z zs ih =>
    have away := List.nodup_cons.mp nd
    rcases List.mem_cons.mp am with rfl|ar <;> rcases List.mem_cons.mp bm with rfl|br
    · rfl
    · exact False.elim (away.1 (List.mem_map.mpr ⟨b,br,eq.symm⟩))
    · exact False.elim (away.1 (List.mem_map.mpr ⟨a,ar,eq⟩))
    · exact ih away.2 ar br

/-- At most two genuine upper frames with the specified physical lower
    holder can be opposite-paired to a lower frame on a single search. -/
theorem charged_at_most_two {T : BinaryTree Nat} (bst : T.IsBST) (x : Nat) (xt : x∈T)
    (p : Option Nat) (E : Finset Nat)
    (sites : ∀y∈E,x<y ∧ whereLower y none T=p ∧
      ∃a,a<x ∧ Mates (descend T x).2 y a) : E.card≤2 := by
  classical
  let Close (y : Nat) := ∃a, (⟨p,y,a⟩:Closing)∈endsAt x none none (visited T x)
  let A:=E.filter Close
  let B:=E.filter (fun y => ¬Close y)
  have ca : A.card≤1 := by
    apply card_le_one.mpr
    intro y ym z zm
    obtain ⟨a,ac⟩:= (mem_filter.mp ym).2
    obtain ⟨b,bc⟩:= (mem_filter.mp zm).2
    have equal:=same_owner (native_end_owners bst x) ac bc rfl
    exact congrArg Closing.upper equal
  have credit (y) (ym:y∈B) : ∃a,p=some a ∧ next a (visited T x)=some y := by
    obtain ⟨inE,fail⟩:=mem_filter.mp ym
    obtain ⟨above,owner,a,below,mate⟩:=sites y inE
    have adjacent : Adjacent y a (visited T x) := by
      rw [visited_native bst xt]
      exact adjacent_append (mates_adj mate) _
    obtain ⟨l,r,forward|back⟩:=adjacent
    · exact False.elim (fail ⟨a,owner ▸ closing_site bst x y a above below l r forward⟩)
    · obtain ⟨pEq,nxt⟩:=opening_site bst x y a below l r back
      exact ⟨a,owner.symm.trans pEq,nxt⟩
  have cb : B.card≤1 := by
    apply card_le_one.mpr
    intro y ym z zm
    obtain ⟨a,pa,ay⟩:=credit y ym
    obtain ⟨b,pb,bz⟩:=credit z zm
    obtain rfl := Option.some.inj (pa.symm.trans pb)
    exact Option.some.inj (ay.symm.trans bz)
  have both : A.card+B.card=E.card := card_filter_add_card_filter_not ..
  omega

end
end SplayTraversal.Physical.GapHolder
#print axioms SplayTraversal.Physical.GapHolder.charged_at_most_two
