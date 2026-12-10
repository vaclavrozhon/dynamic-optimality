import Splay.SummableMoment
import Splay.RelaxedSignedSites
import Splay.DistinctAge

/-! Signed height descent on the shortened lists. The only rejected-site
measure is the eighth root of the durable lag plus the actual age and buffer.
Every positive level of an occurrence has a different slack. -/
namespace DequeSplay.Relaxed.Trace.Summable
open Finset SplayAllAge
noncomputable section

variable {κ : ℕ} {H : Trace κ} {X : Type*}

def risk (right : X→H.Receipt) (age buf : X→ℕ) (o : X) :=
  (right o).trueLag.sqrt.sqrt.sqrt + age o + buf o

theorem risk_budget (E : Finset X) (right : X→H.Receipt) (age buf : X→ℕ)
    (distinct : ∀x∈E,∀y∈E,right x=right y → age x=age y → x=y) :
    (∑o∈E,risk right age buf o) ≤
      3*(∑o∈E,(1+age o))+(∑o∈E,buf o)+2000004*volume H := by
  classical
  let count (e : H.Receipt) := (E.filter (fun o=>right o=e)).card
  let lag (e : H.Receipt) := e.trueLag.sqrt.sqrt
  have fibers := sum_fiberwise_of_maps_to (t:=Finset.univ)
    (g:=right) (fun o (_:o∈E)=>mem_univ _) (fun o=> (lag (right o)).sqrt)
  have one (e : H.Receipt) :
      (∑o∈E.filter (fun o=>right o=e),(lag (right o)).sqrt) = count e*(lag e).sqrt := by
    calc
      _ = ∑_o∈E.filter (fun o=>right o=e),(lag e).sqrt :=
        sum_congr rfl (fun o mem=>by rw [(mem_filter.mp mem).2])
      _ = _ := by simp [count]
  simp_rw [one] at fibers
  have mixed := SplayRoundAge.mixed_lag Finset.univ count lag
  rw [fibers] at mixed
  have squares:=SplayRoundAge.square_fibers E Finset.univ right age (fun _ _=>mem_univ _) distinct
  change (∑e,count e^2) ≤ _ at squares
  have mass:=lag_fourth_moment H
  change (∑e,lag e) ≤ _ at mass
  have less : (∑o∈E,(lag (right o)).sqrt) ≤ 2*(∑o∈E,(1+age o))+2000004*volume H := by omega
  have ages : (∑o∈E,age o) ≤ ∑o∈E,(1+age o) := sum_le_sum (fun o _=>by omega)
  simp only [risk,sum_add_distrib] at ages less ⊢
  change (∑o∈E,(lag (right o)).sqrt)+_+_ ≤ _
  omega

private theorem root_to_eighth {n w : ℕ} (small : n.sqrt.sqrt.sqrt < w) : n < w^8 := by
  have step {x a : ℕ} (h : x.sqrt < a) : x < a^2 := by
    by_contra! fail
    exact (Nat.not_le_of_gt h) (Nat.le_sqrt'.mpr fail)
  have one := step small
  have two := step one
  have three := step two
  convert three using 1; ring

/-- Sufficient conditions for the actual physical two-case count at any
accepted site, including the observation with an empty physical buffer. -/
theorem small_risk {right : X→H.Receipt} {age buf : X→ℕ} {o : X} {w : ℕ}
    (small : risk right age buf o < w) :
    (right o).trueLag < w^8 ∧ age o < w^8 ∧ buf o ≤ w := by
  unfold risk at small
  have a : (right o).trueLag.sqrt.sqrt.sqrt < w := by omega
  have wpos : 0 < w := by omega
  have grow : w≤w^8 := by
    simpa using Nat.pow_le_pow_right wpos (show 1≤8 by decide)
  exact ⟨root_to_eighth a,by omega,by omega⟩

def accepted (E : Finset X) (u l r : X→ℕ) (b j g : ℕ) :=
  (sitesAt E u l j g).filter (fun o=>r o<b*(g+1))

private theorem failed_sum (E : Finset X) (u l r : X→ℕ)
    (R : Finset ℕ) (b : ℕ) (bp : 0<b) :
    b*(∑j∈R,∑g∈R,((sitesAt E u l j g).filter (fun o=>b*(g+1)≤r o)).card) ≤ ∑o∈E,r o := by
  classical
  let A:=R×ˢR
  let eligible (o : X) (a : ℕ×ℕ) := l o<a.1 ∧ a.1≤u o ∧ u o-a.1=a.2 ∧ b*(a.2+1)≤r o
  let levels (o : X) := A.filter (eligible o)
  have shift : (∑j∈R,∑g∈R,((sitesAt E u l j g).filter (fun o=>b*(g+1)≤r o)).card) =
      ∑o∈E,(levels o).card := by
    have cross := sum_product (s:=R) (t:=R) (fun p : ℕ×ℕ => ((sitesAt E u l p.1 p.2).filter (fun o=>b*(p.2+1)≤r o)).card)
    rw [←cross]
    simp only [sitesAt,filter_filter,levels,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    rintro ⟨j,g⟩ _
    simp only [eligible,and_assoc]
  rw [shift,mul_sum]
  apply sum_le_sum
  intro o _
  have inject : Set.InjOn Prod.snd (↑(levels o) : Set (ℕ×ℕ)) := by
    rintro ⟨j,g⟩ h ⟨i,s⟩ h' eq
    obtain ⟨_,_,jhi,jg,_⟩:=mem_filter.mp h
    obtain ⟨_,_,ihi,is,_⟩:=mem_filter.mp h'
    dsimp at jhi jg ihi is eq; exact Prod.ext (by omega) eq
  have pay := distinct_lag_levels (levels o) Prod.snd b ((r o)^2) bp inject (fun z h=>by
    exact Nat.pow_le_pow_left (mem_filter.mp h).2.2.2.2 _)
  simpa using pay

private theorem polynomial (w : ℕ) :
    (w^8+1)^3*(w+2)^2 ≤ 32*(w^2+1)^14 := by
  have l : w^8≤(w^2+1)^4 := by
    rw [show w^8=(w^2)^4 by ring]; exact Nat.pow_le_pow_left (by omega) 4
  have nz : 0 < (w^2+1)^4 := by positivity
  have lhs := Nat.pow_le_pow_left (show w^8+1≤2*(w^2+1)^4 by omega) 3
  have rhs := Nat.pow_le_pow_left (show w+2≤2*(w^2+1) by nlinarith [Nat.le_mul_self w]) 2
  exact (Nat.mul_le_mul lhs rhs).trans_eq (by ring)

theorem signed_budget {V : Type*} (keys : Finset V) (F : V→ℕ)
    (E : Finset X) (u l r : X→ℕ) (top b C : ℕ) (bp : 0<b)
    (bounded : ∀o∈E,u o≤top)
    (slots : ∀j g, (accepted E u l r b j g).card ≤
      C*((b*(g+1))^8+1)^3*(b*(g+1)+2)^2*2^j*
        (keys.filter (fun v=>j+g≤gainHeight F v)).card) :
    b*(∑o∈E,(u o-l o)) ≤
      b*((32*C*(b^2+1)^14)*(6*polyConst 28))*(keys.card+∑v∈keys,F v)+(∑o∈E,r o) := by
  classical
  let R:=range (top+1)
  let bad := fun j g=> (sitesAt E u l j g).filter (fun o=>b*(g+1)≤r o)
  let good := accepted E u l r b
  have all := coordinate_cover E u l top bounded good bad (by
    intro j _ g _ o mem
    by_cases s:r o<b*(g+1)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,s⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,by omega⟩))
  have paid := good_sum keys F R R b (32*C) 14 (fun j g=>(good j g).card) (by
    intro j _ g _
    apply (slots j g).trans
    have x:=polynomial (b*(g+1))
    let w := b*(g+1)
    let q := (keys.filter (fun v=>j+g≤gainHeight F v)).card
    change C*(w^8+1)^3*(w+2)^2*2^j*q ≤ (32*C)*(w^2+1)^14*2^j*q
    apply Nat.mul_le_mul_right q
    apply Nat.mul_le_mul_right (2^j)
    calc
      _ = C*((w^8+1)^3*(w+2)^2) := by ac_rfl
      _ ≤ C*(32*(w^2+1)^14) := Nat.mul_le_mul_left C x
      _ = _ := by ac_rfl)
  have rejected := failed_sum E u l r R b bp
  change b*(∑j∈R,∑g∈R,(bad j g).card) ≤ _ at rejected
  calc
    _ ≤ b*((∑j∈R,∑g∈R,(good j g).card)+(∑j∈R,∑g∈R,(bad j g).card)) := Nat.mul_le_mul_left _ all
    _ = b*(∑j∈R,∑g∈R,(good j g).card)+b*(∑j∈R,∑g∈R,(bad j g).card) := by ring
    _ ≤ _ := (Nat.add_le_add (Nat.mul_le_mul_left _ paid) rejected).trans_eq (by ac_rfl)
end
end DequeSplay.Relaxed.Trace.Summable
