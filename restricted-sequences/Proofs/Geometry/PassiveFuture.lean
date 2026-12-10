import Geometry.PassiveInsertion

namespace DequeSplit.PassiveFrontier
open DequeHeights DequePathSearch

def bill (t : Int) (P : Finset Int) : List Int → Nat
  | [] => 0
  | b::bs => (high P b).card+bill (t+1) (next P b t) bs

theorem next_small {P : Finset Int} {t : Int} (fresh : ∀v∈P,v<t) (cut : Int) :
    ∀v∈next P cut t,v<t+1 := by
  intro v m
  unfold next at m
  split at m
  · rcases Finset.mem_insert.mp m with rfl|m
    · omega
    · have :=fresh v (Finset.mem_filter.mp m).1;omega
  · have :=fresh v (Finset.mem_filter.mp m).1;omega

theorem future_compare (A B : Finset Int) (t : Int) (cuts : List Int)
    (cover : Covers A B) (fresh : ∀v∈A,v<t) :
    bill t A cuts≤bill t B cuts+(A \ B).card := by
  induction cuts generalizing A B t with
  | nil => simp [bill]
  | cons x xs ih =>
    have step:=compare_step cover x t
    have rest:=ih _ _ _ (covers_next cover x t fresh) (next_small fresh x)
    simp only [bill];omega

private theorem next_mono {A B : Finset Int} (ab : A⊆B) (cut t : Int) :
    next A cut t⊆next B cut t := by
  have hi : high A cut⊆high B cut:=fun v m=>Finset.mem_filter.mpr ⟨ab (Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2⟩
  have lo : low A cut⊆low B cut:=fun v m=>Finset.mem_filter.mpr ⟨ab (Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2⟩
  by_cases a : (high A cut).Nonempty
  · have b:=a.mono hi
    simpa [next,a,b] using Finset.insert_subset_insert t lo
  · by_cases b : (high B cut).Nonempty
    · simpa [next,a,b] using lo.trans (Finset.subset_insert t _)
    · simpa [next,a,b] using lo

private theorem silent {A : Finset Int} {b t : Int} (h : ∀v∈A,v≤b) :
    high A b=∅ ∧ next A b t=A := by
  have hi : high A b=∅:=by ext v;simp [high];grind
  have lo : low A b=A:=Finset.filter_true_of_mem h
  simp [hi,lo,next]

/-- If the successful inserted row dominates the old prefix and pays all lost
record labels, at least one genuinely extra contact remains for that row. -/
theorem strict_bill (A B : Finset Int) (s t : Int) (cuts : List Int) (fee : Nat)
    (paid : (A \ B).card≤fee) (positive : 0<fee) (topB : s∈B) (boundB : ∀v∈B,v≤s)
    (boundA : ∀v∈A,v<s) (now : s<t) :
    bill t A cuts+1≤fee+bill t B cuts := by
  have covers : Covers A B:=fun v m=>⟨s,topB,le_of_lt (boundA v m)⟩
  induction cuts generalizing t with
  | nil => simp [bill];omega
  | cons cut cuts ih =>
    by_cases hit : cut<s
    · have top : s∉A:=fun m=>lt_irrefl _ (boundA _ m)
      have c2 : Covers (insert s A) B:=by
        intro v m;rcases Finset.mem_insert.mp m with rfl|mv
        · exact ⟨v,topB,le_rfl⟩
        · exact covers v mv
      have first:=compare_step c2 cut t
      have newhigh : high (insert s A) cut=insert s (high A cut):=by ext v; simp [high];grind
      have no : s∉high A cut:=by simp [high,top]
      have diff : insert s A \ B=A \ B:=by ext v;by_cases e : v=s <;> simp_all
      rw [newhigh,Finset.card_insert_of_notMem no,diff] at first
      have subs : next A cut t \ next B cut t ⊆ next (insert s A) cut t \ next B cut t:=
        Finset.sdiff_subset_sdiff_left _ (next_mono (Finset.subset_insert s A) cut t)
      have le:=Finset.card_le_card subs
      have fresh : ∀v∈A,v<t:=fun v m=>(boundA v m).trans now
      have rest:=future_compare _ _ _ cuts (covers_next covers cut t fresh) (next_small fresh cut)
      simp only [bill];omega
    · obtain ⟨a,na⟩:=silent (t:=t) (fun v m=>show v≤cut by have :=boundA v m;omega)
      obtain ⟨b,nb⟩:=silent (t:=t) (fun v m=>show v≤cut by have :=boundB v m;omega)
      simpa [bill,a,na,b,nb] using ih (t+1) (by omega)

#print axioms strict_bill
end DequeSplit.PassiveFrontier
