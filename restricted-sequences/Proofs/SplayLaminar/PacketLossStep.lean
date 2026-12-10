import SplayLaminar.PacketPendingStep
import SplayLaminar.PacketPendingFibers

/-! Physical root populations of permanently unselected packets. -/
namespace SplayLaminar.Packet
open DequeSplay DequeSplay.Tree DequeSplay.Relaxed SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Sweep
variable {n hi : Nat} (H : Sweep n hi) {f : Nat→Nat}

/-- The names charged for volume of packet p on an own date. -/
def fineGround (f : Nat→Nat) (Z : Finset Nat) (i : Fin n) (p : Pkt) : Finset Nat :=
  ((H.step i).roots \ H.selected f).filter (fun y=>H.fineOrigin f Z y=p)

theorem fineGround_convex (mono : Monotone f) (one : H.Singles f)
    {Z : Finset Nat} (cover : ∀y∈(H.state 0).inorder,y∈H.selected f → y∈Z)
    {i : Fin n} {p : Pkt} {a b y : Nat} (am:a∈H.fineGround f Z i p)
    (bm:b∈H.fineGround f Z i p) (hit:y∈(H.step i).roots) (ay:a≤y) (yb:y≤b) :
    y∈H.fineGround f Z i p := by
  obtain ⟨aa,ae⟩:=mem_filter.1 am
  obtain ⟨bb,be⟩:=mem_filter.1 bm
  obtain ⟨ar,au⟩:=mem_sdiff.1 aa
  obtain ⟨br,bu⟩:=mem_sdiff.1 bb
  have left:=H.root_external mono one au ar
  have right:=H.root_external mono one bu br
  have ab:=ae.trans be.symm
  have current:y∈(H.state 0).inorder:=by
    cases rEq:(H.step i).ownMatch with
    | none =>
      have src: (H.step i).source=none:=by simp [SweepRow.source,rEq]
      have contra:=(H.step i).active_own hit
      rw [src] at contra
      contradiction
    | some m =>
      have source:y∈(H.state i.castSucc).inorder := by
        have helper {h l l' t u} (r:SweepRow h l l' t u) (ord:t.Ordered)
            (bounds:∀v∈t.inorder,l≤v) (seen:y∈r.roots) : y∈t.inorder := by
          cases r with
          | idle | far => simp [SweepRow.roots] at seen
          | own x T m bst has lx hx sx shape tape =>
            have pre := near_inorder (m:=m) seen
            rw [shape,clip_filter _ bst] at pre
            rw [clip_filter _ bst]
            obtain ⟨name,h⟩:=List.mem_filter.1 pre
            obtain ⟨low,upper⟩:=of_decide_eq_true h
            exact List.mem_filter.2 ⟨name,decide_eq_true ⟨lx.trans low,upper⟩⟩
        exact helper (H.step i) (H.ordered _) (H.real_floor _) hit
      exact ((H.inventory _ _).1 source).1
  have gap:=congrArg Prod.snd ab
  have outside:y∉H.selected f:=by
    intro sel
    rcases ay.eq_or_lt with eq|less
    · exact au (eq ▸ sel)
    exact (ne_of_lt (GapProjection.fine_increase less yb (cover y current sel))) gap
  have ext:=H.root_external mono one outside hit
  have mid:=origin_convex H.init mono (Finset.Subset.refl _) a left y ext b right ay yb (congrArg Prod.fst ab)
  have lm:=GapProjection.fine_monotone Z ay
  have hm:=GapProjection.fine_monotone Z yb
  change GapProjection.fineColor Z a=GapProjection.fineColor Z b at gap
  refine mem_filter.2 ⟨mem_sdiff.2 ⟨hit,outside⟩,?_⟩
  rw [←ae]
  exact Prod.ext mid (by change GapProjection.fineColor Z y=GapProjection.fineColor Z a;omega)

/-- Strict physical shrinking from any billed loss date, and quarter
thinning if all the exposed unselected names of its packet are paired. -/
theorem loss_span_step (mono : Monotone f) (one:H.Singles f)
    {Z:Finset Nat} (cover : ∀y∈(H.state 0).inorder,y∈H.selected f → y∈Z) {p:Pkt}
    {i j:Fin n} (billed:(i,p)∈H.lossRows f Z) (ij:i<j) :
    (H.fineGround f Z j p).card < (H.fineGround f Z i p).card ∧
    ((∀y∈H.fineGround f Z i p,y∉(H.step i).unmatched) → 4≤(H.fineGround f Z i p).card →
      4*(H.fineGround f Z j p).card≤3*(H.fineGround f Z i p).card) := by
  let G:=H.fineGround f Z i p
  let next:=H.fineGround f Z j p
  obtain ⟨x,xout,loss,xp⟩:=(H.mem_lossRows _).1 billed
  have old:= (H.step i).loss_active (H.ordered _) loss
  have xm:x∈G:=mem_filter.2 ⟨mem_sdiff.2 ⟨old,xout⟩,xp⟩
  have before {y} (m:y∈next) : y∈G ∧ ¬(H.step i).Loses y := by
    obtain ⟨set_,yp⟩:=mem_filter.1 m
    obtain ⟨yr,yo⟩:=mem_sdiff.1 set_
    have back:=H.same_packet_wait mono one xout yo old yr (congrArg Prod.fst (xp.trans yp.symm)) ij.le
    exact ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨back,yo⟩,yp⟩,fun lost=>H.no_later_after_loss mono one yo lost ij yr⟩
  have sub : next⊆G:=fun _ m=>(before m).1
  have strict := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub,fun eq=>(before (eq ▸ xm)).2 loss⟩)
  refine ⟨strict,?_⟩
  intro clean size
  have ne:G.Nonempty:=⟨x,xm⟩
  let a:=G.min' ne
  let b:=G.max' ne
  have am:a∈G:=min'_mem ..;have bm:b∈G:=max'_mem ..
  have region:G=(H.step i).roots.filter (fun y=>a≤y ∧ y≤b):=by
    ext y
    constructor
    · intro ym
      exact mem_filter.2 ⟨(mem_sdiff.1 (mem_filter.1 ym).1).1,min'_le _ _ ym,le_max' _ _ ym⟩
    · intro m
      obtain ⟨hit,lo,hi'⟩:=mem_filter.1 m
      exact H.fineGround_convex mono one cover am bm hit lo hi'
  have clean_ (y) (single:y∈(H.step i).unmatched) (low:a≤y) (high:y≤b) : False:=by
    have seen := (H.step i).single_root (SweepRow.unmatched_in single (mem_singleton_self y))
    exact clean y (H.fineGround_convex mono one cover am bm seen low high) single
  have count: G.card≤2*(G.filter (H.step i).Loses).card+2 :=by
    have raw:=(H.step i).interval_coverage a b clean_
    rw [region,filter_filter]
    simpa [and_assoc] using raw
  have sep : Disjoint next (G.filter (H.step i).Loses):=
    Finset.disjoint_left.2 (fun _ m l=>(before m).2 (mem_filter.1 l).2)
  have both : next∪G.filter (H.step i).Loses ⊆ G := Finset.union_subset sub (filter_subset ..)
  have cap := card_le_card both
  rw [card_union_of_disjoint sep] at cap
  change 4*next.card≤3*G.card
  change 4≤G.card at size
  omega

end Sweep
end
end SplayLaminar.Packet
#print axioms SplayLaminar.Packet.Sweep.loss_span_step
