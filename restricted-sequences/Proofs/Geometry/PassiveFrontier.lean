import Geometry.PreorderRow
import Mathlib.Data.Finset.Card

/-! The strict record frontier of a passive interval as seen by a future
ordinary query on its near side. Labels are past dates, not key ranks. -/
namespace DequeSplit.PassiveFrontier
open DequeHeights

def high (P : Finset Int) (b : Int) := P.filter (fun h=>b<h)
def low (P : Finset Int) (b : Int) := P.filter (fun h=>h≤b)
def next (P : Finset Int) (b t : Int) : Finset Int :=
  if (high P b).Nonempty then insert t (low P b) else low P b

def frontier : List Int → Finset Int
  | [] => ∅
  | x::xs => insert x (high (frontier xs) x)

theorem label_mem {xs : List Int} {v : Int} (h : v∈frontier xs) : v∈xs := by
  induction xs with
  | nil => simp [frontier] at h
  | cons x xs ih =>
    simp only [frontier,Finset.mem_insert,high,Finset.mem_filter] at h
    rcases h with rfl|⟨hp,_⟩
    · simp
    · exact List.mem_cons_of_mem _ (ih hp)

private theorem high_high (P : Finset Int) (a b : Int) :
    high (high P a) b=high P (max a b) := by
  ext v; simp [high,max_lt_iff,and_assoc,and_left_comm,and_comm]

private theorem high_cons (x b : Int) (xs : List Int) :
    high (frontier (x::xs)) b=
      if b<x then insert x (high (frontier xs) x) else high (frontier xs) b := by
  ext v
  by_cases h : b<x
  · by_cases mem : v∈frontier xs <;> simp [frontier,high,h,mem] <;> omega
  · by_cases mem : v∈frontier xs <;> simp [frontier,high,h,mem] <;> omega

theorem scan_count (xs : List Int) (b t : Int) (fresh : Below t xs) :
    (scanFrom t b xs).count t=(high (frontier xs) b).card := by
  induction xs generalizing b with
  | nil => simp [scanFrom,frontier,high]
  | cons x xs ih =>
    have old : x<t:=fresh x (by simp)
    have tail : Below t xs:=fun v m=>fresh v (by simp [m])
    rw [high_cons]
    by_cases h : b<x
    · simp [h,scanFrom,ih _ tail,high]
    · simp [h,scanFrom,ih _ tail,show x≠t by omega]

theorem scan_frontier (xs : List Int) (b t : Int) (fresh : Below t xs) :
    frontier (scanFrom t b xs)=next (frontier xs) b t := by
  induction xs generalizing b with
  | nil => simp [frontier,scanFrom,next,high,low]
  | cons x xs ih =>
    have old : x<t:=fresh x (by simp)
    have tail : Below t xs:=fun v m=>fresh v (by simp [m])
    by_cases hit : b<x
    · have empty : high (frontier (scanFrom t x xs)) t=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v h
        obtain ⟨mem,lt⟩:=Finset.mem_filter.mp h
        rcases scan_mem t x xs (label_mem mem) with rfl|m
        · omega
        · have :=tail v m;omega
      have yes : (high (frontier (x::xs)) b).Nonempty := ⟨x,by simp [high,frontier,hit]⟩
      have tiny : low (frontier (x::xs)) b=∅ := by
        ext v; simp [low,frontier,high];omega
      rw [next,ite_eq_left yes,tiny];simp [scanFrom,hit,frontier,empty]
    · simp only [scanFrom,ite_eq_right hit,frontier,ih b tail]
      have hhi:=high_cons x b xs
      simp only [frontier,ite_eq_right hit] at hhi
      simp only [next,hhi]
      by_cases h : (high (frontier xs) b).Nonempty
      · simp only [h,↓reduceIte];ext v;by_cases mem : v∈frontier xs <;> simp [low,high,mem] <;> omega
      · simp only [h,↓reduceIte];ext v;by_cases mem : v∈frontier xs <;> simp [low,high,mem] <;> omega

/-- An old productive probe is productive on the augmented frontier. -/
def Covers (A B : Finset Int) := ∀a∈A,∃b∈B,a≤b

theorem covers_hit {A B : Finset Int} (cover : Covers A B) (cut : Int)
    (ha : (high A cut).Nonempty) : (high B cut).Nonempty := by
  obtain ⟨a,ma⟩:=ha
  obtain ⟨aa,above⟩:=Finset.mem_filter.mp ma
  obtain ⟨b,bb,ab⟩:=cover a aa
  exact ⟨b,Finset.mem_filter.mpr ⟨bb,by omega⟩⟩

theorem covers_next {A B : Finset Int} (cover : Covers A B) (cut t : Int)
    (fresh : ∀a∈A,a<t) : Covers (next A cut t) (next B cut t) := by
  intro a ma
  by_cases hb : (high B cut).Nonempty
  · have top : t∈next B cut t:=by simp [next,hb]
    refine ⟨t,top,?_⟩
    unfold next at ma
    split at ma
    · rcases Finset.mem_insert.mp ma with rfl|ma
      · rfl
      · exact le_of_lt (fresh a (Finset.mem_filter.mp ma).1)
    · exact le_of_lt (fresh a (Finset.mem_filter.mp ma).1)
  · have ha : ¬(high A cut).Nonempty:=fun h=>hb (covers_hit cover cut h)
    simp only [next,ite_eq_right ha,low,Finset.mem_filter] at ma
    obtain ⟨b,bb,ab⟩:=cover a ma.1
    have hlow : b≤cut:=by
      by_contra! highb
      exact hb ⟨b,Finset.mem_filter.mpr ⟨bb,highb⟩⟩
    exact ⟨b,by simpa [next,hb,low] using And.intro bb hlow,ab⟩

private theorem fee_split (A B : Finset Int) (cut : Int) :
    (high A cut).card + (low (A \ B) cut).card ≤ (high B cut).card + (A \ B).card := by
  have decomp : high A cut \ high B cut = high (A \ B) cut := by ext v; by_cases hb : v∈B <;> simp [high,hb]
  have hi := Finset.card_le_card_sdiff_add_card (s:=high A cut) (t:=high B cut)
  rw [decomp] at hi
  have part : (low (A \ B) cut).card + (high (A \ B) cut).card = (A \ B).card := by
    have e:=Finset.card_filter_add_card_filter_not (s:=A \ B) (p:=fun v=>v≤cut)
    simpa [low,high,not_le] using e
  omega

/-- All lost partial labels are charged only once, even across an arbitrary
number of subsequent exterior probes. -/
theorem compare_step {A B : Finset Int} (cover : Covers A B) (cut t : Int) :
    (high A cut).card+((next A cut t) \ (next B cut t)).card ≤ (high B cut).card+(A \ B).card := by
  have incl : next A cut t \ next B cut t ⊆ low (A \ B) cut := by
    intro v m
    by_cases hb : (high B cut).Nonempty
    · by_cases ha : (high A cut).Nonempty <;>
        simp [next,ha,hb,low] at m ⊢ <;> grind
    · have ha : ¬(high A cut).Nonempty:=fun h=>hb (covers_hit cover cut h)
      simp [next,ha,hb,low] at m ⊢;grind
  have c:=Finset.card_le_card incl
  have d:=fee_split A B cut
  omega

#print axioms compare_step
end DequeSplit.PassiveFrontier
