import SplayLaminar.PacketStarts
import SplayLaminar.CappedPhysicalHolder
import SplayLaminar.GapFarColors

/-! Intersecting the ordered initial external-owner packets with a fixed
set of rank cuts adds their numbers of intervals, even if untracked
coordinates have been removed before counting. -/
namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree SplayLaminar.Arm.Capped SplayTraversal.Fringe Finset
noncomputable section

def ConvexOnNames {α : Type*} (Y : Finset Nat) (f : Nat→α) : Prop :=
  ∀a∈Y,∀b∈Y,∀c∈Y, a≤b → b≤c → f a=f c → f b=f a

theorem mono_convex {Y : Finset Nat} {f : Nat→Nat} (h : Monotone f) : ConvexOnNames Y f := by
  intro a _ b _ c _ ab bc ac
  have l:=h ab;have r:=h bc;omega

private def firstFor {α : Type*} [DecidableEq α] (Y : Finset Nat) (f : Nat→α) : Finset Nat :=
  Y.filter (fun x=>∀q∈Y,f q=f x → x≤q)

private theorem first_card {α : Type*} [DecidableEq α] (Y : Finset Nat) (f : Nat→α) :
    (firstFor Y f).card=(Y.image f).card := by
  classical
  have reps:(firstFor Y f).image f=Y.image f:=by
    ext a;constructor
    · rintro h
      obtain ⟨y,ym,eq⟩:=mem_image.1 h
      exact mem_image.2 ⟨y,(mem_filter.1 ym).1,eq⟩
    · intro h
      obtain ⟨y,ym,eq⟩:=mem_image.1 h
      let F:=Y.filter (fun t=>f t=a)
      have contains:y∈F:=mem_filter.2 ⟨ym,eq⟩
      let z:=F.min' ⟨y,contains⟩
      have inF:z∈F:=min'_mem _ _
      obtain ⟨zY,az⟩:=mem_filter.1 inF
      refine mem_image.2 ⟨z,mem_filter.2 ⟨zY,?_⟩,az⟩
      intro q qm qeq
      exact min'_le _ _ (mem_filter.2 ⟨qm,qeq.trans az⟩)
  rw [←reps]
  symm
  apply card_image_of_injOn
  intro x xm y ym eq
  exact le_antisymm ((mem_filter.1 xm).2 y (mem_filter.1 ym).1 eq.symm)
    ((mem_filter.1 ym).2 x (mem_filter.1 xm).1 eq)

private theorem prior {γ : Type*} [DecidableEq γ] {Y : Finset Nat} {x : Nat}
    (xy:x∈Y) (v:Nat→γ) (no:x∉firstFor Y v) : ∃a∈Y,v a=v x ∧ a<x := by
  by_contra! fails
  exact no (mem_filter.2 ⟨xy,fun q qm eq=> fails q qm eq⟩)

set_option maxHeartbeats 1000000 in
theorem joint_card {α β : Type*} [DecidableEq α] [DecidableEq β] (Y : Finset Nat)
    (f : Nat→α) (g : Nat→β) (cf : ConvexOnNames Y f) (cg : ConvexOnNames Y g) :
    (Y.image (fun x=>(f x,g x))).card ≤ (Y.image f).card+(Y.image g).card := by
  classical
  have subset:firstFor Y (fun x=>(f x,g x)) ⊆ firstFor Y f ∪ firstFor Y g := by
    intro x xm
    obtain ⟨xy,first⟩:=mem_filter.1 xm
    by_contra h
    have nf:x∉firstFor Y f:=fun hf=>h (mem_union_left _ hf)
    have ng:x∉firstFor Y g:=fun hg=>h (mem_union_right _ hg)
    obtain ⟨a,am,af,ax⟩:=prior xy f nf
    obtain ⟨b,bm,bg,bx⟩:=prior xy g ng
    rcases le_total a b with ab|ba
    · have both:=cf a am b bm x xy ab bx.le af
      have bad:=first b bm (Prod.ext (both.trans af) bg)
      omega
    · have both:=cg b bm a am x xy ba ax.le bg
      have bad:=first a am (Prod.ext af (both.trans bg))
      omega
  have bound:=(card_le_card subset).trans (card_union_le ..)
  simpa only [first_card] using bound

def origin (t : Tree) (f : Nat→Nat) (y : Nat) : Nat×Nat :=
  (boundCode ((smaller y none t).map f), f y+1)

def externalNames (t : Tree) (f : Nat→Nat) : Finset Nat :=
  t.inorder.toFinset.filter (fun y=>(origin t f y).1<(origin t f y).2)

theorem origin_convex {t : Tree} (ord : t.Ordered) {f : Nat→Nat} (mono : Monotone f)
    {Y : Finset Nat} (sub : Y⊆externalNames t f) : ConvexOnNames Y (origin t f) := by
  intro a am b bm c cm ab bc ac
  have cmemb {z} (zm:z∈Y) := (List.mem_toFinset.1 (mem_filter.1 (sub zm)).1)
  have ex {z} (zm:z∈Y) := (mem_filter.1 (sub zm)).2
  have fc:f a=f c := by have eq:=congrArg Prod.snd ac; change f a+1=f c+1 at eq;omega
  have fb:f b=f a := mono_convex mono a am b bm c cm ab bc fc
  have ca:(origin t f a).1=(origin t f c).1 := congrArg Prod.fst ac
  have down {x z : Nat} (xm:x∈Y) (zm:z∈Y) (order:x≤z) (same:f x=f z) :
      (origin t f z).1≤(origin t f x).1 := by
    rcases order.eq_or_lt with rfl|lt
    · rfl
    · exact owner_colors_reverse ord mono (stored ord none (cmemb xm))
        (stored ord none (cmemb zm)) same lt (ex zm)
  apply Prod.ext
  · have l:=down am bm ab fb.symm
    have r:=down bm cm bc (fb.trans fc)
    omega
  · change f b+1=f a+1
    rw [fb]

theorem protected_packets {t : Tree} (ord : t.Ordered) {f : Nat→Nat} (mono : Monotone f)
    {Y : Finset Nat} (sub : Y⊆externalNames t f) (Z : Finset Nat) :
    (Y.image (fun x=>(origin t f x,GapProjection.fineColor Z x))).card ≤
      2*(palette t f).card + Z.card + 2 := by
  let g:=GapProjection.fineColor Z
  have raw:=joint_card Y (origin t f) g (origin_convex ord mono sub) (mono_convex (GapProjection.fine_monotone Z))
  have a:Y.image (origin t f)⊆externalPackets t f := by
    intro e em
    obtain ⟨y,ym,rfl⟩:=mem_image.1 em
    obtain ⟨tree,external⟩:=mem_filter.1 (sub ym)
    exact mem_filter.2 ⟨mem_image.2 ⟨(y,smaller y none t),Multiset.mem_toFinset.2
      (stored ord none (List.mem_toFinset.1 tree)),rfl⟩,external⟩
  have b:Y.image g⊆Finset.range (Z.card+1):=by
    intro v vm
    obtain ⟨x,_,rfl⟩:=mem_image.1 vm
    exact mem_range.2 (Nat.lt_succ_of_le (card_filter_le _ _))
  have one:=(card_le_card a).trans (external_count t ord f mono)
  have two:=card_le_card b
  rw [card_range] at two
  change (Y.image (fun x=>(origin t f x,g x))).card ≤ _
  omega

#print axioms joint_card
#print axioms origin_convex
#print axioms protected_packets
end
end SplayLaminar.Packet
