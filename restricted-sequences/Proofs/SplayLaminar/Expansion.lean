module
public import SplayLaminar.Tiles
import Mathlib.Tactic

/-! The actual dates charged to each child range are already paid by
coarse visits to the corresponding projected rank. -/
@[expose] public section
namespace SplayLaminar
open Finset Classical
noncomputable section
namespace Scene
variable {ι : Type*} [DecidableEq ι] (S : Scene ι) (M : Mesh S.labels)

theorem tile_total_dates :
    (∑u∈M.tiles,((S.perTile M u).image S.date).card)≤
      M.total (fun k P=>(S.reduce M k P).account.cost) := by
  let code := fun z:ι=>(S.date z,M.label (S.destination M z).1 (S.key z) (S.destination M z).2)
  have eq (k : Nat) (P : Band) : (S.reduce M k P).fine=(S.reduce M k P).occupied.image code := by
    apply image_congr
    intro z zm
    have at' := (mem_filter.1 (S.active_filter M k P ▸ zm)).2
    change (S.date z,M.label k (S.key z) P)=_
    simp only [code,at']
  have total : M.total (fun k P=>(S.reduce M k P).account.cost)=
      (S.occupied.image (fun z=>(S.destination M z,code z))).card := by
    apply Eq.trans _ (S.groups_eq M code)
    unfold Mesh.total
    apply sum_congr rfl
    intro k _
    exact sum_congr rfl (fun P _=>congrArg Finset.card (eq k P))
  rw [total]
  unfold perTile
  rw [sum_image_fibers S.occupied M.tiles (S.tile M) S.date (fun _ zm=>S.tile_mem M zm)]
  let recover := fun (k : Nat) (P : Band) (i : Nat) =>
    if h:i<(M.children k P).card then choose (M.index_surj h) else (⟨0,0⟩ : Band)
  have inverse {k : Nat} {P B : Band} (bm : B∈M.children k P) :
      recover k P (M.index k P B)=B := by
    simp only [recover,dif_pos (M.index_lt bm)]
    obtain ⟨hm,eq⟩ := choose_spec (M.index_surj (M.index_lt bm))
    exact M.index_inj hm bm eq
  let back := fun u:((Nat×Band)×(Nat×Nat))=>((u.1.1,recover u.1.1 u.1.2 u.2.2),u.2.1)
  let stored := S.occupied.image (fun z=>(S.destination M z,code z))
  have sub : S.occupied.image (fun z=>(S.tile M z,S.date z)) ⊆ stored.image back := by
    intro d dm
    obtain ⟨z,zm,rfl⟩ := mem_image.1 dm
    refine mem_image.2 ⟨_,mem_image_of_mem _ zm,?_⟩
    have fit : M.Piece (S.owner z) (S.destination M z).1 (S.destination M z).2 (S.key z) :=
      M.place_spec (S.owner_spec zm).2 (S.live _ (mem_filter.1 zm).1)
    simp only [back,code,tile,Mesh.label,inverse (M.as_child fit.1 fit.2.2.1)]
  exact (card_le_card sub).trans card_image_le

theorem expand_fringe (b : Nat) (oracle : S.Primitive b) (e : Nat) :
    Fringe b e (M.total (fun k P=>(S.reduce M k P).account.cost)) S.account.partners
      S.account.volume (S.labels*M.depth) S.account.cost := by
  let cost := fun (u : Nat×Band) =>((S.perTile M u).image (fun z=>(S.date z,S.key z))).card
  have one (u : Nat×Band) (mem : u∈M.tiles) :
      Fringe b e (((S.perTile M u).image S.date).card) (∑z∈S.perTile M u,S.partner z)
        (∑z∈S.perTile M u,S.volume z) (u.2.hi-u.2.lo) (cost u) := by
    obtain ⟨k,B⟩ := u
    have bill := oracle B (S.perTile M (k,B)) (S.tile_single M mem) Nat id
      (fun _ _ _ _ _ s t eq=>by simp only [id_eq] at *;omega) e
    simpa only [image_id,Nat.card_Ico,id_eq,cost] using bill
  have combined := sum_fringe M.tiles b e _ _ _ _ _ _ _ _ _ one (S.tile_total_dates M)
    (S.tile_weight M S.partner).le (S.tile_weight M S.volume).le M.tile_sizes.le
  exact (Nat.cast_le.2 (S.tile_total_cost M)).trans combined

def makeBundle (b : Nat) (eligible : Accounts→Prop) (oracle : S.Primitive b)
    (child : ∀k<M.depth,∀P∈M.blocks k,eligible (S.reduce M k P).account) :
    Bundle (I:=S.account) M b eligible where
  child := fun k P=>(S.reduce M k P).account
  in_family := child
  labels := fun _ _ _ _=>rfl
  partners := (S.total_weight M S.partner).le
  volume := (S.total_weight M S.volume).le
  direct := S.direct_fringe M b oracle
  expand := S.expand_fringe M b oracle

#print axioms makeBundle
end Scene
end
end SplayLaminar
