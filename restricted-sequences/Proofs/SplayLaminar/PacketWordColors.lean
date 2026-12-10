import SplayLaminar.PacketSingletonCensus
import SplayLaminar.PacketWindowMirror

/-! When the true own source lies inside a live interval, the omitted
lower prefix costs one Boolean incidence over the phase for each color
that ever occupies such a prefix. -/
namespace SplayLaminar.Packet
open BinaryTree SplayTree SplayOrdinary DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {t u : Tree}

def retiredNames (r:SweepRow hi l l' t u) : Finset Nat :=
  t.inorder.toFinset.filter (fun z=>∃x,r.source=some x ∧ z<x)

theorem retired_data (r:SweepRow hi l l' t u) {y} (mem:y∈r.retiredNames) :
    y∈t.inorder ∧ ∃x,r.source=some x ∧ y<x ∧ l'=x+1 := by
  obtain ⟨live,x,got,bound⟩:=mem_filter.1 mem
  rcases r.source_step with ⟨nil,_⟩|⟨v,vv,_,next⟩
  · rw [nil] at got;contradiction
  · have eq:x=v:=Option.some.inj (got.symm.trans vv)
    exact ⟨List.mem_toFinset.1 live,x,got,bound,eq ▸ next⟩

theorem all_tape_names (m:NearMatch) {y:Nat} (mem:y∈(ownTape m).unzip.1) : y∈nearKeys m := by
  induction m with
  | source=>simp [ownTape] at mem
  | single a A m ih=>
    change y∈a::(ownTape m).unzip.1 at mem
    exact List.mem_cons.2 ((List.mem_cons.1 mem).imp_right ih)
  | pair b B a A m ih=>
    change y∈b::a::(ownTape m).unzip.1 at mem
    rcases List.mem_cons.1 mem with e|r
    · exact List.mem_cons.2 (.inl e)
    · exact List.mem_cons_of_mem b (List.mem_cons.2 ((List.mem_cons.1 r).imp_right ih))

theorem touches_roots (r:SweepRow hi l l' t u) : r.contactsAt⊆r.roots := by
  cases r with
  | idle | far=>exact Finset.empty_subset _
  | own x T m bst has lx hx source shape tape=>
    intro y ym
    exact List.mem_toFinset.2 (all_tape_names m (List.mem_toFinset.1 ym))

theorem source_root (r:SweepRow hi l l' t u) {x} (src:r.source=some x) : x∈r.roots := by
  cases r with
  | idle | far=>contradiction
  | own y T m bst has lx hx source shape tape=>
    have name:m.sourceName=x:=Option.some.inj src
    apply List.mem_toFinset.2
    rw [←name]
    suffices h:∀a:NearMatch,a.sourceName∈nearKeys a from h m
    intro k
    induction k <;> simp_all [nearKeys,NearMatch.sourceName]

theorem original_colors {T:BinaryTree Nat} {x:Nat} {r:SweepRow hi l l' t u}
    (bst:T.IsBST) (has:x∈T) (real:r.Original T x True) (shape:t=clip l hi T)
    (quiet:x<l → hitsIn l hi T x=[]) (f:Nat→Nat) :
    (colors f (hitsIn l hi T x)).card ≤ (r.retiredNames.image f).card+(r.roots.image f).card+(colors f r.farVisits).card := by
  have sub:(colors f (hitsIn l hi T x))⊆((r.retiredNames.image f)∪(r.roots.image f))∪colors f r.farVisits := by
    intro c cm
    obtain ⟨y,ym,rfl⟩:=Finset.mem_image.1 cm
    have seen:=List.mem_toFinset.1 ym
    change y∈hitsIn l hi T x at seen
    obtain ⟨visit,range⟩:=List.mem_filter.1 seen
    change decide (l≤y ∧ y≤hi)=true at range
    obtain ⟨ly,yh⟩:=of_decide_eq_true range
    rcases lt_or_ge x l with left|low
    · rw [quiet left] at seen;contradiction
    rcases lt_or_ge hi x with far|upper
    · have e:r.farVisits=hitsIn l hi T x:=by simpa [far] using real.farVisits
      exact mem_union_right _ (mem_image_of_mem f (List.mem_toFinset.2 (e ▸ seen)))
    have source:r.source=some x:=by simpa [low,upper] using real.source
    apply mem_union_left
    rcases lt_trichotomy y x with small|same|big
    · apply mem_union_left
      apply mem_image_of_mem
      apply mem_filter.2
      refine ⟨List.mem_toFinset.2 ?_,x,source,small⟩
      rw [shape,clip_filter _ bst]
      exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 (visited_mem visit),decide_eq_true ⟨ly,yh⟩⟩
    · exact mem_union_right _ (mem_image_of_mem f (same ▸ r.source_root source))
    · apply mem_union_right
      apply mem_image_of_mem
      apply r.touches_roots
      cases q:r.ownMatch with
      | none=>simp [SweepRow.source,q] at source
      | some m=>
        rw [r.original_contacts real q bst has]
        exact List.mem_toFinset.2 (List.mem_filter.2 ⟨visit,decide_eq_true ⟨big,yh⟩⟩)
  have one:=card_le_card sub
  have a:=card_union_le (r.retiredNames.image f) (r.roots.image f)
  have b:=card_union_le ((r.retiredNames.image f)∪(r.roots.image f)) (colors f r.farVisits)
  omega
end SweepRow
namespace Sweep
variable {n hi : Nat}

theorem retired_colors (H:Sweep n hi) (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) :
    (∑i,((H.step i).retiredNames.image f).card) ≤ (palette (H.state 0) f).card := by
  let C:=fun i=>(H.step i).retiredNames.image f
  have apart {i j:Fin n} (order:i<j) : Disjoint (C i) (C j) := by
    refine Finset.disjoint_left.2 ?_
    intro c im jm
    obtain ⟨y,ym,eq⟩:=mem_image.1 im
    obtain ⟨z,zm,ez⟩:=mem_image.1 jm
    obtain ⟨before,x,source,small,cut⟩:=(H.step i).retired_data ym
    obtain ⟨live,_,_,_⟩:=(H.step j).retired_data zm
    have rise:=H.floor_mono (show i.succ≤j.castSucc from order)
    have low:=H.real_floor j.castSucc _ live
    rw [cut] at rise
    have zy:x<z:=by omega
    have am:=((H.inventory _ _).1 before).1
    have left:=mono small.le
    have right:=mono zy.le
    have same:=one i x source y am (by omega)
    omega
  have all:(univ.biUnion C).card=∑i,(C i).card := Finset.card_biUnion
    (fun i _ j _ neq=>by rcases lt_or_gt_of_ne neq with h|h;exact apart h;exact (apart h).symm)
  change (∑i,(C i).card)≤_
  rw [←all]
  apply card_le_card
  intro c cm
  obtain ⟨i,_,inside⟩:=mem_biUnion.1 cm
  obtain ⟨y,ym,rfl⟩:=mem_image.1 inside
  have start:=((H.inventory _ _).1 ((H.step i).retired_data ym).1).1
  exact List.mem_toFinset.2 (List.mem_map_of_mem start)

theorem word_colors {lo : Fin (n+1)→Nat} {a b:Fin (n+1)} {T : BinaryTree Nat} {w:Fin n→Nat}
    (P:Proper T w lo hi a b) (H:Sweep n hi) (cuts:∀i,H.cut i=lo (phaseDate a b i))
    (states:∀i,H.state i=clip (H.cut i) hi (splaySeq T w (phaseDate a b i)))
    (real:∀i,(H.step i).Original (splaySeq T w i.castSucc) (w i) (i∈during a b))
    (f:Nat→Nat) (mono:Monotone f) (one:H.Singles f) :
    (∑i∈during a b,(colors f (rowHits T w i (lo i.castSucc) hi)).card) ≤
      (palette (H.state 0) f).card+(∑i,((H.step i).roots.image f).card)+H.farCells f := by
  let bill:=fun i=>((H.step i).retiredNames.image f).card+((H.step i).roots.image f).card+(colors f (H.step i).farVisits).card
  have localPrice (i:Fin n) (im:i∈during a b) : (colors f (rowHits T w i (lo i.castSucc) hi)).card≤bill i := by
    have clock:=((phase_ends P.ordered i).1 im).1
    have floor:H.cut i.castSucc=lo i.castSucc:=(cuts _).trans (congrArg lo clock)
    have tree:H.state i.castSucc=clip (H.cut i.castSucc) hi (splaySeq T w i.castSucc):=(states i.castSucc).trans (by rw [clock])
    have actual:(H.step i).Original (splaySeq T w i.castSucc) (w i) True:=by simpa only [im] using real i
    have paid:=SweepRow.original_colors (seq_bst P.bst w _) (seq_member (P.has i) w _) actual tree
      (fun small=>by rw [floor] at small ⊢;exact P.low i im small) f
    simpa only [floor,rowHits,bill] using paid
  have total: (∑i∈during a b,(colors f (rowHits T w i (lo i.castSucc) hi)).card)≤∑i,bill i :=
    (Finset.sum_le_sum localPrice).trans (Finset.sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _))
  simp only [bill,sum_add_distrib] at total
  have retire:=H.retired_colors f mono one
  unfold farCells
  omega

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.word_colors
