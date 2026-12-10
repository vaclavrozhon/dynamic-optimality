import SplayLaminar.PacketCoarseMeter
import SplaySplit.PerturbedSweepProject
import SplaySplit.PerturbedSingletonSites

namespace SplaySplit.Perturbed.Packet
open DequeSplay DequeSplay.StaticPath DequeSplay.RightCompiler DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayLaminar.GapProjection (Covers fineColor)
open SplayLaminar.Packet
noncomputable section
attribute [local instance] Classical.propDecidable

def selectedLossList (S:Finset Nat) (m:NearMatch) :=
  ((nearPairs m).map Prod.snd).filter (fun b=>b∈S)

theorem chosen_length (S:Finset Nat) (m:NearMatch) :
    (selectedLossList S m).length=SplayLaminar.GapProjection.trackedLosses S m := by
  induction m with
  | source=>rfl
  | single z Z m ih=>exact ih
  | pair b B a A m ih=>by_cases mem:b∈S <;>
      simpa [selectedLossList,nearPairs,SplayLaminar.GapProjection.trackedLosses,mem] using ih

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

def losingPackets (r:SweepRow hi l l' t u) (S:Finset Nat) (p:Nat→Sweep.Pkt) :=
  ((r.roots \ S).filter r.Loses).image p

theorem before_suffix (r:SweepRow hi l l' t u):r.atMatch.inorder <:+ t.inorder := by
  cases r with
  | idle | far=>rfl
  | own x T m bst has lx xh src shape tape=>
    obtain ⟨_,hist,_⟩:=SplayLaminar.ArmWord.retire_batch T bst lx (hi:=hi)
    have inv {t u:DequeSplay.Tree} {a b:Nat} (h:SplayLaminar.ArmWord.History t u a b):u.inorder <:+ t.inorder:=by
      induction h with
      | nil=>rfl
      | next act _ ih=>
        apply ih.trans
        cases act with
        | near m=>exact ⟨[m.sourceName],m.inorder.symm⟩
        | far m=>rw [m.after_keys]
    change m.before.inorder <:+ _
    rw [shape]
    exact inv hist

theorem costs (r:SweepRow hi l l' t u) (ord:t.Ordered) (f:Nat→Nat) (mono:Monotone f)
    (Z S D:Finset Nat) (cap : Nat) (p:Nat→Sweep.Pkt) (coarse:∀y,(p y).1.2=f y+1)
    (fine:∀y,(p y).2=fineColor Z y) (inventory:∀y∈r.atMatch.inorder,y∈D)
    (global:(r.atMatch.inorder++[cap]).Pairwise (·<·)) (cover:Covers Z S (r.atMatch.inorder++[cap])) :
    let losing:=r.losingPackets S p
    let singles:=(r.selectedSingles (D\S)).image p
    let chosen:=r.selectedSingles S
    (r.projectionSingles Z cap≤2*losing.card+singles.card+chosen.card) ∧
    ((r.roots.image f).card≤r.paidOwn+singles.card+chosen.card+2*(r.selectionLosses S+losing.card)) := by
  cases r with
  | idle | far=>simp [losingPackets,projectionSingles,selectionLosses,selectedSingles,paidOwn,roots]
  | own x T m bst has lx hx src shape tape=>
    let row:=SweepRow.own l x T m bst has lx hx src shape tape
    let L:=row.losingPackets S p
    let U:=(row.selectedSingles (D\S)).image p
    let A:=row.selectedSingles S
    have mord:=clip_order x hi T bst
    rw [←shape] at mord
    have root {y} (one:y∈singleNames m):y∈m.before.inorder:=by
      have mark:=(mem_singleNames m).1 one
      have key:y∈(ownTape m).unzip.1.toFinset:=by simp;exact ⟨Role.single,mark⟩
      apply near_inorder (m:=m)
      rw [roots_tape]
      exact mem_insert_of_mem key
    have chosen {y} (one:y∈singleNames m) (mem:y∈S):y∈A:=
      mem_filter.2 ⟨mem,(mem_singleNames m).1 one⟩
    have singles {y} (one:y∈singleNames m) (outside:y∉S):p y∈U:=
      mem_image_of_mem _ (mem_filter.2 ⟨mem_sdiff.2 ⟨inventory y (root one),outside⟩,(mem_singleNames m).1 one⟩)
    have lost {a b} (link:(a,b)∈nearPairs m) (outside:b∉S):p b∈L:=by
      have bm:=(pair_adjacent m mord link).2.1
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_sdiff.2 ⟨bm,outside⟩,(show row.Loses b from ⟨a,link⟩)⟩)
    have paid:=near_single_meter m cap Z S (L.image Prod.snd) (U.image Prod.snd) A
      cover global (fun a b edge out=>fine b ▸ mem_image_of_mem Prod.snd (lost edge out))
      (fun y one out=>fine y ▸ mem_image_of_mem Prod.snd (singles one out)) (fun _=>chosen)
    have record:=roots_colored m mord f mono
    let project:=fun b:Sweep.Pkt=>b.1.2-1
    have proj (y):project (p y)=f y:=by simp [project,coarse]
    have cardS:((singleNames m).image f).card≤U.card+A.card:=by
      have sub:(singleNames m).image f⊆(U.image project)∪(A.image f):=by
        intro z zm
        obtain ⟨y,one,rfl⟩:=mem_image.1 zm
        by_cases sel:y∈S
        · exact mem_union_right _ (mem_image_of_mem _ (chosen one sel))
        · exact mem_union_left _ (proj y ▸ mem_image_of_mem project (singles one sel))
      exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
    have cardL:(lossColors m f).card≤SplayLaminar.GapProjection.trackedLosses S m+L.card:=by
      let list:=selectedLossList S m
      have sub:lossColors m f⊆(list.toFinset.image f)∪(L.image project):=by
        intro z zm
        obtain ⟨⟨a,b⟩,edge,rfl⟩:=mem_image.1 zm
        have link:=List.mem_toFinset.1 edge
        by_cases sel:b∈S
        · exact mem_union_left _ (mem_image_of_mem _ (List.mem_toFinset.2 (List.mem_filter.2
            ⟨List.mem_map.2 ⟨(a,b),link,rfl⟩,decide_eq_true sel⟩)))
        · exact mem_union_right _ (proj b ▸ mem_image_of_mem project (lost link sel))
      have bill:=(card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
      have size:list.toFinset.card≤SplayLaminar.GapProjection.trackedLosses S m:=(List.toFinset_card_le _).trans_eq (chosen_length S m)
      omega
    have one:(L.image Prod.snd).card≤L.card:=card_image_le
    have two:(U.image Prod.snd).card≤U.card:=card_image_le
    change (SplayLaminar.GapProjection.nearSingles Z cap m≤2*L.card+U.card+A.card) ∧ (((ends m).image f).card≤1+U.card+A.card+2*(SplayLaminar.GapProjection.trackedLosses S m+L.card))
    exact ⟨by omega,by omega⟩

end SweepRow

namespace Sweep
variable {n hi:Nat} (H:Sweep n hi)

theorem rows_eq {f:Nat→Nat} {Z:Finset Nat} :
    (H.lossRows f Z).card=∑i:Fin n,((H.step i).losingPackets (H.selected f) (H.fineOrigin f Z)).card := by
  let E:=H.lossRows f Z
  have all:∀e∈E,e.1∈(univ:Finset (Fin n)):=by simp
  rw [show (H.lossRows f Z).card=∑i:Fin n,(E.filter (fun e=>e.1=i)).card from card_eq_sum_card_fiberwise all]
  apply sum_congr rfl
  intro i _
  let F:=E.filter (fun e=>e.1=i)
  have inj:Set.InjOn (fun e:Fin n×Pkt=>e.2) (F:Set (Fin n×Pkt)):=by
    intro a am b bm eq
    exact Prod.ext ((mem_filter.1 am).2.trans (mem_filter.1 bm).2.symm) eq
  have image:F.image Prod.snd=(H.step i).losingPackets (H.selected f) (H.fineOrigin f Z):=by
    ext b
    constructor
    · intro hit
      obtain ⟨⟨j,p⟩,row,rfl⟩:=mem_image.1 hit
      obtain ⟨event,rfl⟩:=mem_filter.1 row
      obtain ⟨y,out,lose,pk⟩:=(H.mem_lossRows (j,p)).1 event
      exact mem_image.2 ⟨y,mem_filter.2 ⟨mem_sdiff.2
        ⟨(H.step j).loss_active (H.ordered _) lose,out⟩,lose⟩,pk⟩
    · intro hit
      obtain ⟨y,mem,rfl⟩:=mem_image.1 hit
      obtain ⟨outside,loses⟩:=mem_filter.1 mem
      exact mem_image.2 ⟨(i,H.fineOrigin f Z y),mem_filter.2 ⟨(H.mem_lossRows _).2
        ⟨_,(mem_sdiff.1 outside).2,loses,rfl⟩,rfl⟩,rfl⟩
  rw [←card_image_of_injOn inj,image]

def nearCells (f:Nat→Nat) := ∑i:Fin n,((H.step i).roots.image f).card

def chosenSingles (S:Finset Nat) := ∑i:Fin n,((H.step i).selectedSingles S).card

def quietSingles (f:Nat→Nat) (Z:Finset Nat) :=
  ∑i:Fin n,(((H.step i).selectedSingles ((H.state 0).inorder.toFinset\H.selected f)).image (H.fineOrigin f Z)).card

theorem row_invoices {f:Nat→Nat} (mono:Monotone f) (cap:Nat) (upper:∀y∈(H.state 0).inorder,y<cap) :
    let S:=H.selected f
    let Z:=H.marked S cap
    (∑i:Fin n,(H.step i).projectionSingles Z cap) ≤ 2*(H.lossRows f Z).card+H.quietSingles f Z+H.chosenSingles S ∧
    H.nearCells f ≤ (∑i:Fin n,(H.step i).paidOwn)+H.quietSingles f Z+H.chosenSingles S+
      2*((∑i:Fin n,(H.step i).selectionLosses S)+(H.lossRows f Z).card) := by
  let S:=H.selected f
  let Z:=H.marked S cap
  let D:=(H.state 0).inorder.toFinset
  let p:=H.fineOrigin f Z
  have base:=H.marked_cover S cap
  have row (i:Fin n):=(H.step i).before_suffix.trans (H.suffix_initial i.castSucc)
  have inv (i:Fin n) (y:Nat) (yl:y∈(H.step i).atMatch.inorder):y∈D:=
    List.mem_toFinset.2 ((row i).subset yl)
  have full:((H.state 0).inorder++[cap]).Pairwise (·<·):=
    List.pairwise_append.2 ⟨H.init,by simp,fun y ym z zm=>List.mem_singleton.1 zm ▸ upper y ym⟩
  have ord (i:Fin n):((H.step i).atMatch.inorder++[cap]).Pairwise (·<·):=by
    obtain ⟨u,eq⟩:=row i
    rw [←eq,List.append_assoc] at full
    exact (List.pairwise_append.1 full).2.1
  have cv (i:Fin n):Covers Z S ((H.step i).atMatch.inorder++[cap]):=by
    obtain ⟨u,eq⟩:=row i
    intro l x y r xy chosen
    exact base (u++l) x y r (by rw [←eq];simp [List.append_assoc,xy]) chosen
  have fees (i:Fin n):=(H.step i).costs (H.ordered _) f mono Z S D cap p (fun _=>rfl) (fun _=>rfl)
    (inv i) (ord i) (cv i)
  have projected:=sum_le_sum (s:=univ) (fun i _=>(fees i).1)
  have raw:=sum_le_sum (s:=univ) (fun i _=>(fees i).2)
  dsimp only at projected raw ⊢
  rw [H.rows_eq]
  constructor
  · simpa only [D,S,Z,p,quietSingles,chosenSingles,sum_add_distrib,Finset.mul_sum] using projected
  · simpa only [D,S,Z,p,nearCells,quietSingles,chosenSingles,sum_add_distrib,Finset.mul_sum,Nat.mul_add] using raw

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.row_invoices
