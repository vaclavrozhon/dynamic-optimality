import SplayLaminar.SparseBills
import SplayLaminar.SparseContacts

/-! A source-free physical gap admits the singleton-name estimate with
startup proportional only to the dictionary names actually encountered. -/
namespace SplayLaminar.Preorder.PartialExecution
open SplayTraversal.Physical SplayTraversal.Fringe Finset Classical
noncomputable section
variable (E : PartialExecution)

theorem single_card {D : Finset Nat} {F : Band} {A : Finset (Nat×Nat)}
    (sf : (E.scene D).Single F A) :
    A.card≤15*(A.image Prod.fst).card+2*(∑z∈A,E.fee z)+9*(A.image Prod.snd).card := by
  by_cases non : A.Nonempty
  · obtain ⟨R⟩:=E.primitive_span sf non
    let U:=A.image Prod.snd
    let V:=fun i : Fin E.dates=>(rowHits E.initial E.word i R.lo R.hi).toFinset
    let main:=(during R.start R.stop).biUnion (fun i=>(V i).image (fun y=>(i.val,y)))
    let tail:=U.image (fun y=>(R.stop.val,y))
    have inside : A⊆main ∪ tail := by
      intro z zm
      have h:=R.covers z zm
      rcases h.2.2.2.eq_or_lt with atEnd|before
      · apply mem_union_right _
        exact mem_image.2 ⟨_,mem_image_of_mem Prod.snd zm,Prod.ext atEnd.symm rfl⟩
      · obtain ⟨ht,_,_⟩:=E.sites_mem.1 (sf.fits z zm).1
        let i : Fin E.dates:=⟨z.1,ht⟩
        apply mem_union_left _
        exact mem_biUnion.2 ⟨i,during_mem.2 ⟨h.2.2.1,before⟩,
          mem_image.2 ⟨z.2,List.mem_toFinset.2 (R.visible z zm i rfl),rfl⟩⟩
    have count : A.card≤ (∑i∈during R.start R.stop,(V i).card)+U.card :=
      (card_le_card inside).trans ((card_union_le ..).trans (Nat.add_le_add
        (card_biUnion_le.trans (sum_le_sum (fun _ _=>card_image_le))) card_image_le))
    have cost:=sparse_color_span E.word E.initialBST E.present E.skeleton.word_injective R.ranks R.start R.stop R.times
      (fun i im=>R.virgin i (during_mem.1 im).2) R.active id monotone_id U
      (fun i im y hit=>mem_image_of_mem Prod.snd (R.saturated i im y hit)) 1 (by decide)
    have billed:=cost.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1
      (Nat.add_le_add (Nat.mul_le_mul_left 15 R.probe_bill) (Nat.mul_le_mul_left 2 (R.partner_bill sf))))
      (le_refl _)) (le_refl _))
    norm_num [colors] at billed
    change (∑i∈during R.start R.stop,(V i).card)≤_ at billed
    change _≤_+9*U.card
    omega
  · simp [not_nonempty_iff_eq_empty.1 non]

def byColor (D : Finset Nat) (c : Nat) := (E.scene D).sites.filter (fun z=>color D z.2=c)

theorem source_marked_eq (D : Finset Nat) {p x : Nat} (mark : p∈D) (eq : color D x=color D p) : x=p := by
  rcases lt_trichotomy x p with less|same|more
  · exact ((color_strict less (.inr mark)).ne eq).elim
  · exact same
  · exact ((color_strict more (.inl mark)).ne eq.symm).elim

theorem color_visits (D : Finset Nat) (marked : ∀i : Fin E.dates,E.word i∈D)
    (c : Nat) (valid : c<2*D.card+1) :
    (E.byColor D c).card ≤ 15*((E.byColor D c).image Prod.fst).card+
      2*(∑z∈E.byColor D c,E.fee z)+9*((E.byColor D c).image Prod.snd).card := by
  let A:=E.byColor D c
  by_cases known : ∃i : Fin E.dates,color D (E.word i)=c
  · obtain ⟨i,col⟩:=known
    have only (z : Nat×Nat) (m : z∈A) : z.2=E.word i :=
      source_marked_eq D (marked i) ((mem_filter.1 m).2.trans col.symm)
    have eq : (A.image Prod.fst).card=A.card:=card_image_of_injOn
      (fun x xm y ym xy=>Prod.ext xy ((only x xm).trans (only y ym).symm))
    change A.card≤15*(A.image Prod.fst).card+2*(∑z∈A,E.fee z)+9*(A.image Prod.snd).card
    omega
  · let F : Band:=⟨c,c+1⟩
    have exactBand (x : Nat) : F.Has x ↔ x=c := by change c≤x ∧ x<c+1 ↔ _;omega
    have sf : (E.scene D).Single F A := by
      refine ⟨⟨Nat.le_refl _ |> Nat.lt_succ_of_le,valid⟩,?_,?_,?_⟩
      · intro z zm
        exact ⟨(mem_filter.1 zm).1,(exactBand _).2 (mem_filter.1 zm).2⟩
      · intro x _ y _ z zm fit _ _
        exact mem_filter.2 ⟨zm,(exactBand _).1 fit⟩
      · intro z zm t _ x inF q
        obtain ⟨time,eq⟩:=q
        exact known ⟨⟨t,time⟩,eq.trans ((exactBand _).1 inF)⟩
    exact E.single_card sf

#print axioms color_visits
end
end SplayLaminar.Preorder.PartialExecution
