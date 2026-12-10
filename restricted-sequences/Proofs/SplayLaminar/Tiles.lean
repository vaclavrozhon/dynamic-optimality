module
public import SplayLaminar.Single
import Mathlib.Tactic

/-! A tile is an actual child block in a numbered level. Its source-rank
range and lifetime come from the original physical visits. -/
@[expose] public section
namespace SplayLaminar
open Finset Classical
noncomputable section

def Mesh.tiles {g : Nat} (M : Mesh g) : Finset (Nat×Band) :=
  (range M.depth).biUnion (fun k=>(M.blocks (k+1)).image (fun B=>(k,B)))

theorem Mesh.mem_tiles {g : Nat} (M : Mesh g) {k : Nat} {B : Band} :
    (k,B)∈M.tiles ↔ k<M.depth ∧ B∈M.blocks (k+1) := by simp [Mesh.tiles]

theorem Mesh.tile_sizes {g : Nat} (M : Mesh g) :
    (∑t∈M.tiles, (t.2.hi-t.2.lo))=g*M.depth := by
  rw [Mesh.tiles,sum_biUnion]
  · convert M.expansion_arity using 1
    apply sum_congr rfl
    intro k _
    rw [sum_image]
    exact fun _ _ _ _ eq=>congrArg Prod.snd eq
  · intro k _ l _ ne
    apply disjoint_left.2
    intro u um vm
    obtain ⟨B,_,eq⟩ := mem_image.1 um
    obtain ⟨C,_,eq'⟩ := mem_image.1 vm
    exact ne (congrArg Prod.fst (eq.trans eq'.symm))

namespace Scene
variable {ι : Type*} [DecidableEq ι] (S : Scene ι) (M : Mesh S.labels)

def tile (z : ι) : Nat×Band :=
  let k := (S.destination M z).1
  (k, M.cell (k+1) (S.key z))
def perTile (u : Nat×Band) : Finset ι := S.occupied.filter (fun z=>S.tile M z=u)

theorem tile_mem {z : ι} (zm : z∈S.occupied) : S.tile M z∈M.tiles := by
  have p := M.place_spec (S.owner_spec zm).2 (S.live _ (mem_filter.1 zm).1)
  exact M.mem_tiles.2 ⟨p.2.1,mem_image.2 ⟨_,mem_range.2 p.1,rfl⟩⟩

theorem tile_info {k : Nat} {B : Band} {z : ι} (zm : z∈S.perTile M (k,B)) :
    z∈S.occupied ∧ M.Piece (S.owner z) k (M.parent k B) (S.key z) ∧
    M.cell (k+1) (S.key z)=B := by
  obtain ⟨occ,eq⟩ := mem_filter.1 zm
  have k' : (S.destination M z).1=k := congrArg Prod.fst eq
  have cb : M.cell (k+1) (S.key z)=B := by simpa only [tile,k'] using congrArg Prod.snd eq
  have live := S.live _ (mem_filter.1 occ).1
  have spec : M.Piece (S.owner z) (S.destination M z).1 (S.destination M z).2 (S.key z) :=
    M.place_spec (S.owner_spec occ).2 live
  have pc := M.child_parent (k:=k) live
  rw [cb] at pc
  rw [k'] at spec
  rw [←spec.2.2.1,←pc] at spec
  exact ⟨occ,spec,cb⟩

theorem tile_of_routed {k : Nat} {P B : Band} {t : Nat} {Z : Finset Nat} {z : ι}
    (zm : z∈S.sites) (date : S.date z=t) (route : S.windows.Routed M k P t Z)
    (hit : S.key z∈Z) (cb : M.cell (k+1) (S.key z)=B) : z∈S.perTile M (k,B) := by
  obtain ⟨_,F,fm,rfl⟩ := route
  rw [←date] at fm
  have p := (mem_filter.1 hit).2
  have occ : z∈S.occupied := mem_filter.2 ⟨zm,F,fm,M.piece_has p⟩
  have own := S.owner_eq occ fm (M.piece_has p)
  rw [own] at p
  have dest : S.destination M z=(k,P) := (M.place_iff (S.owner_spec occ).2 p.1).2 p
  exact mem_filter.2 ⟨occ,by simp [tile,dest,cb]⟩

theorem tile_single {k : Nat} {B : Band} (bm : (k,B)∈M.tiles) :
    S.Single B (S.perTile M (k,B)) := by
  have block := (M.mem_tiles.1 bm).2
  let P := M.parent k B
  have event {z : ι} (zm : z∈S.perTile M (k,B)) :
      ∃ X,S.windows.Routed M k P (S.date z) X ∧ S.key z∈X := by
    obtain ⟨occ,p,_⟩ := S.tile_info M zm
    have mem : S.key z∈M.pieces (S.owner z) k P := mem_filter.2 ⟨mem_range.2 p.1,p⟩
    exact ⟨_,⟨⟨_,mem⟩,_,(S.owner_spec occ).1,rfl⟩,mem⟩
  refine ⟨M.block_valid block,?_,?_,?_⟩
  · intro z zm
    obtain ⟨occ,p,cb⟩ := S.tile_info M zm
    exact ⟨(mem_filter.1 occ).1,cb ▸ M.inside _ _ p.1⟩
  · intro a am b bm z zm bz az zb
    have zc : M.cell (k+1) (S.key z)=B := by
      have base := M.cell_at_lo block
      have valid := M.block_valid block
      exact (M.const (k+1) B.lo _ (valid.1.trans_le valid.2) (by rw [base];exact bz)).trans base
    obtain ⟨X,rx,ax⟩ := event am
    obtain ⟨Y,ry,by'⟩ := event bm
    have za := (S.tile_info M am).2.2
    have zB := (S.tile_info M bm).2.2
    have same {v : Nat} {X : Finset Nat} {w : ι} (route : S.windows.Routed M k P v X)
        (wm : S.key w∈X) (wc : M.cell (k+1) (S.key w)=B) : S.key z∈X := by
      obtain ⟨_,F,_,rfl⟩ := route
      have p := (mem_filter.1 wm).2
      have ch := M.child_parent (k:=k) (S.live _ zm)
      rw [zc] at ch
      exact mem_filter.2 ⟨mem_range.2 (S.live _ zm),S.live _ zm,p.2.1,ch.symm,
        zc ▸ (wc ▸ p.2.2.2.1),p.2.2.2.2⟩
    rcases az.eq_or_lt with eq|az'
    · exact S.tile_of_routed M zm eq.symm rx (same rx ax za) zc
    rcases zb.eq_or_lt with eq|zb'
    · exact S.tile_of_routed M zm eq ry (same ry by' zB) zc
    obtain ⟨Z,rZ,hit⟩ := S.windows.child_span M az' zb' rx ry ax by' za zB bz
      ((S.seen _ _).2 ⟨z,zm,rfl,rfl⟩)
    exact S.tile_of_routed M zm rfl rZ hit zc
  · intro z zm t tz x xb q
    obtain ⟨occ,p,cb⟩ := S.tile_info M zm
    exact S.windows.virgin _ _ _ _ tz q (S.owner_spec occ).1
      (Band.has_of_within xb (cb ▸ p.2.2.2.1))

theorem tile_weight (pay : ι→Nat) :
    (∑u∈M.tiles,∑z∈S.perTile M u,pay z)=∑z∈S.occupied,pay z :=
  sum_fiberwise_of_maps_to (fun _ zm=>S.tile_mem M zm) pay

theorem tile_total_cost :
    S.account.cost ≤ ∑u∈M.tiles,((S.perTile M u).image (fun z=>(S.date z,S.key z))).card := by
  rw [show (∑u∈M.tiles,((S.perTile M u).image (fun z=>(S.date z,S.key z))).card)=
      (S.occupied.image (fun z=>(S.tile M z,(S.date z,S.key z)))).card from
    sum_image_fibers _ _ _ _ (fun _ zm=>S.tile_mem M zm)]
  have eq : S.fine=(S.occupied.image (fun z=>(S.tile M z,(S.date z,S.key z)))).image Prod.snd := by
    simp [fine,image_image,Function.comp_def]
  change S.fine.card≤_
  rw [eq]
  exact card_image_le

#print axioms tile_single
end Scene
end
end SplayLaminar
