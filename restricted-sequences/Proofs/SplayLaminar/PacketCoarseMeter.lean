import SplayLaminar.PacketNearMeter

namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section

/-- The true pair intervals of a single minimum row are disjoint. -/
theorem pair_spans (m:NearMatch) (ord:m.before.Ordered) {a b c d:Nat}
    (first:(a,b)∈nearPairs m) (second:(c,d)∈nearPairs m) :
    (a,b)=(c,d) ∨ b<c ∨ d<a := by
  induction m with
  | source=>simp [nearPairs] at first
  | single z Z m ih=>exact ih (node_bounds ord).1 first second
  | pair z Z w W m ih=>
    obtain ⟨inner,_,_,_⟩:=node_bounds ord
    obtain ⟨good,_,less,_⟩:=node_bounds inner
    have small {p q:Nat} (e:(p,q)∈nearPairs m):q<w:=
      less _ (near_inorder (pair_adjacent m good e).2.1)
    rcases List.mem_cons.1 first with yes|aold <;> rcases List.mem_cons.1 second with yep|cold
    · exact .inl (yes.trans yep.symm)
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj yes
      exact .inr (.inr (small cold))
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj yep
      exact .inr (.inl (small aold))
    · exact ih good aold cold

theorem pair_up (m:NearMatch) (ord:m.before.Ordered) {a b:Nat} (hit:(a,b)∈nearPairs m) : a<b := by
  induction m with
  | source=>simp [nearPairs] at hit
  | single z Z m ih=>exact ih (node_bounds ord).1 hit
  | pair y Y x X m ih=>
    obtain ⟨inner,_,left,_⟩:=node_bounds ord
    rcases List.mem_cons.1 hit with eq|old
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
      exact left a (by simp [inorder])
    · exact ih (node_bounds inner).1 old

theorem root_kind (m:NearMatch) {y:Nat} (active:y∈ends m) :
    y=m.sourceName ∨ y∈singleNames m ∨ ∃a b,(a,b)∈nearPairs m ∧ (y=a ∨ y=b) := by
  induction m with
  | source x r=>exact .inl (by simpa [ends,nearKeys,NearMatch.sourceName] using active)
  | single a A m ih=>
    rcases mem_insert.1 (show y∈insert a (ends m) by simpa [ends,nearKeys,NearMatch.sourceName] using active) with eq|old
    · exact .inr (.inl (eq ▸ mem_insert_self _ _))
    · rcases ih old with src|single|pair
      · exact .inl src
      · exact .inr (.inl (mem_insert_of_mem single))
      · exact .inr (.inr pair)
  | pair b B a A m ih=>
    have h:y=b ∨ y=a ∨ y∈ends m:=by simpa [ends,nearKeys] using active
    rcases h with bEq|aEq|old
    · exact .inr (.inr ⟨a,b,List.mem_cons_self,.inr bEq⟩)
    · exact .inr (.inr ⟨a,b,List.mem_cons_self,.inl aEq⟩)
    · rcases ih old with src|single|⟨p,q,h,e⟩
      · exact .inl src
      · exact .inr (.inl single)
      · exact .inr (.inr ⟨p,q,List.mem_cons_of_mem _ h,e⟩)

def lossColors (m:NearMatch) (f:Nat→Nat) := (nearPairs m).toFinset.image (fun e=>f e.2)

theorem roots_colored (m:NearMatch) (ord:m.before.Ordered) (f:Nat→Nat) (mono:Monotone f) :
    ((ends m).image f).card≤1+((singleNames m).image f).card+2*(lossColors m f).card := by
  classical
  let W:=((nearPairs m).toFinset.filter (fun e=>f e.1≠f e.2)).image (fun p=>f p.1)
  have wit (k) (km:k∈W):∃a b,(a,b)∈nearPairs m ∧ f a=k ∧ f a<f b:=by
    obtain ⟨⟨a,b⟩,pw,key⟩:=mem_image.1 km
    obtain ⟨hit,neq⟩:=mem_filter.1 pw
    have real:=List.mem_toFinset.1 hit
    exact ⟨a,b,real,key,lt_of_le_of_ne (mono (pair_up m ord real).le) neq⟩
  let a:=fun k=>if h:k∈W then Classical.choose (wit k h) else 0
  have select (k) (km:k∈W):∃b,(a k,b)∈nearPairs m ∧ f (a k)=k ∧ f (a k)<f b:=by
    simpa [a,km] using Classical.choose_spec (wit k km)
  let b:=fun k=>if h:k∈W then Classical.choose (select k h) else 0
  have yes (k) (km:k∈W): (a k,b k)∈nearPairs m ∧ f (a k)=k ∧ f (a k)<f (b k):=by
    simpa [b,km] using Classical.choose_spec (select k km)
  have small: W.card≤(lossColors m f).card:=by
    apply card_le_card_of_injOn (fun k=>f (b k))
    · intro k km
      exact mem_image_of_mem _ (List.mem_toFinset.2 (yes k km).1)
    · intro k km j jm eq
      obtain ⟨kh,ke,ku⟩:=yes k km
      obtain ⟨jh,je,ju⟩:=yes j jm
      rcases pair_spans m ord kh jh with same|lt|gt
      · exact ke.symm.trans ((congrArg f (Prod.mk.inj same).1).trans je)
      · have ff:=mono lt.le;change f (b k)=f (b j) at eq;omega
      · have ff:=mono gt.le;change f (b k)=f (b j) at eq;omega
  let A:=(singleNames m).image f
  let L:=lossColors m f
  have sub: (ends m).image f⊆ insert (f m.sourceName) ((A∪L)∪W):=by
    intro k km
    obtain ⟨y,ym,rfl⟩:=mem_image.1 km
    rcases root_kind m ym with rfl|one|⟨a,b,edge,half⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ one)))
    · have los:f b∈L:=mem_image_of_mem _ (List.mem_toFinset.2 edge)
      rcases half with rfl|rfl
      · by_cases same:f y=f b
        · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (same ▸ los)))
        · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _
            (mem_filter.2 ⟨List.mem_toFinset.2 edge,same⟩)))
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ los))
  have all:=card_le_card sub
  have q:=card_insert_le (f m.sourceName) ((A∪L)∪W)
  have u:=card_union_le A L
  have v:=card_union_le (A∪L) W
  change W.card≤L.card at small
  change _≤1+A.card+2*L.card
  omega

#print axioms roots_colored
end
end SplayLaminar.Packet
