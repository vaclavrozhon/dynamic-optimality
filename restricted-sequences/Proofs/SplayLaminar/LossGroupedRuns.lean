import SplayLaminar.LossSnapshotColors

/-! A grouped rank can stand for a nested label whenever no two labels alternate.
The number of compressed columns is at most twice the number of group-label pairs. -/
namespace SplayLossRuns
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {S G : Type*} [DecidableEq S] [DecidableEq G]

def names (s : Finset S) (g : S → G) (x : S → Nat) (a : G) :=
  (s.filter (fun i => g i = a)).image x

def labels (s : Finset S) (g : S → G) (x l : S → Nat) (a : G) (y : Nat) : Nat :=
  if e : ∃i∈s,g i=a ∧ x i=y then l e.choose else 0

theorem name_mem {s : Finset S} {g : S→G} {x:S→Nat} {i:S} (im:i∈s) :
    x i∈names s g x (g i) := mem_image_of_mem _ (mem_filter.2 ⟨im,rfl⟩)

theorem label_at {s : Finset S} {g : S→G} {x l : S→Nat}
    (agreement : ∀i∈s,∀j∈s,g i=g j → x i=x j → l i=l j)
    {i:S} (im:i∈s) : labels s g x l (g i) (x i)=l i := by
  have e : ∃j∈s,g j=g i ∧ x j=x i := ⟨i,im,rfl,rfl⟩
  simpa only [labels,dif_pos e] using
    agreement e.choose e.choose_spec.1 i im e.choose_spec.2.1 e.choose_spec.2.2

def NoGroupedAlternation (s : Finset S) (g : S→G) (x l : S→Nat) : Prop :=
  ∀i∈s,∀j∈s,∀k∈s,∀v∈s,g i=g j → g k=g j → g v=g j →
    x i<x j → x j<x k → x k<x v → l i=l k → l j=l v → l i=l j

theorem no_alternation_at {s : Finset S} {g : S→G} {x l : S→Nat}
    (agreement : ∀i∈s,∀j∈s,g i=g j → x i=x j → l i=l j)
    (order : NoGroupedAlternation s g x l) (a : G) :
    NoAlternation (names s g x a) (labels s g x l a) := by
  intro v w y z vm wm ym zm vw wy yz vy wz
  obtain ⟨i,im,rfl⟩:=mem_image.1 vm
  obtain ⟨j,jm,rfl⟩:=mem_image.1 wm
  obtain ⟨k,km,rfl⟩:=mem_image.1 ym
  obtain ⟨t,tm,rfl⟩:=mem_image.1 zm
  obtain ⟨im,ig⟩:=mem_filter.1 im
  obtain ⟨jm,jg⟩:=mem_filter.1 jm
  obtain ⟨km,kg⟩:=mem_filter.1 km
  obtain ⟨tm,tg⟩:=mem_filter.1 tm
  have ai := ig ▸ label_at agreement im
  have aj := jg ▸ label_at agreement jm
  have ak := kg ▸ label_at agreement km
  have at' := tg ▸ label_at agreement tm
  exact ai.trans ((order i im j jm k km t tm (ig.trans jg.symm) (kg.trans jg.symm)
    (tg.trans jg.symm) vw wy yz (ai.symm.trans (vy.trans ak)) (aj.symm.trans (wz.trans at'))).trans aj.symm)

def compressed (s : Finset S) (g : S→G) (x l : S→Nat) (i : S) : Nat :=
  code (names s g x (g i)) (labels s g x l (g i)) (x i)

theorem pair_image_sum {R : Type*} [DecidableEq R] (s : Finset S) (g : S→G) (f:S→R) :
    (s.image (fun i=>(g i,f i))).card =
      ∑a∈s.image g, ((s.filter (fun i=>g i=a)).image f).card := by
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=s.image g) (by
    intro v vm
    obtain ⟨i,im,rfl⟩:=mem_image.1 vm
    exact mem_image_of_mem _ im)]
  apply sum_congr rfl
  intro a _
  have eq : (s.image (fun i=>(g i,f i))).filter (fun v=>v.1=a) =
      ((s.filter (fun i=>g i=a)).image f).image (fun z=>(a,z)) := by
    ext v
    obtain ⟨b,z⟩:=v
    simp only [mem_filter,mem_image,Prod.mk.injEq]
    grind
  rw [eq,card_image_of_injective]
  exact fun _ _ e => congrArg Prod.snd e

theorem compressed_card (s:Finset S) (g:S→G) (x l:S→Nat)
    (agreement : ∀i∈s,∀j∈s,g i=g j → x i=x j → l i=l j) :
    (s.image (fun i=>(g i,compressed s g x l i))).card ≤
      2*(s.image (fun i=>(g i,l i))).card := by
  rw [pair_image_sum,pair_image_sum,Finset.mul_sum]
  apply sum_le_sum
  intro a _
  have eq : ((s.filter (fun i=>g i=a)).image (compressed s g x l)) =
      (names s g x a).image (code (names s g x a) (labels s g x l a)) := by
    change _ = ((s.filter (fun i=>g i=a)).image x).image _
    rw [Finset.image_image]
    apply image_congr
    intro i im
    have ig:=(mem_filter.1 im).2
    simp only [compressed,ig,Function.comp_apply]
  have eqL : (names s g x a).image (labels s g x l a) = ((s.filter (fun i=>g i=a)).image l) := by
    unfold names
    rw [Finset.image_image]
    apply image_congr
    intro i im
    obtain ⟨im,ig⟩:=mem_filter.1 im
    exact ig ▸ label_at agreement im
  rw [eq,←eqL]
  exact codes_card _ _

end
end SplayLossRuns
