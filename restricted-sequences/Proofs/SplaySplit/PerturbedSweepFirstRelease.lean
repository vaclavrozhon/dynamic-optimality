import SplaySplit.PerturbedSweepOrigins
import SplaySplit.PerturbedFirstRelease
import SplayLaminar.PacketRefinement

/-! One native date or one initial fine packet pays each retiring
lower-partner incidence of a permanently unselected packet. -/
namespace SplaySplit.Perturbed.Packet
open BinaryTree SplayTree DequeSplay DequeSplay.Tree DequeSplay.StaticPath DequeSplay.Relaxed
open DequeSplay.RightCompiler SplayTraversal.Fringe SplayLaminar.Arm.Capped Finset
open SplayTraversal.Physical.GapHolder
open SplayLaminar.Packet SplayLaminar.Packet.Retirement
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SweepRow
variable {hi l l' : Nat} {t u : DequeSplay.Tree}

def originalTree : SweepRow hi l l' t u → BinaryTree Nat
  | .own _ _ T .. => T
  | _ => .nil

def pivot (r : SweepRow hi l l' t u) := r.source.getD 0

def retiringSingle (y : Nat) : SweepRow hi l l' t u → Prop
  | .own _ x T m .. => (y,Role.single)∈ownTape m ∧ ∃q,l≤q ∧ q<x ∧ Adjacent y q (SplayTraversal.Physical.visited T x)
  | _ => False

theorem own_origin_data (r : SweepRow hi l l' t u) (h:r.source≠none) :
    r.originalTree.IsBST ∧ r.pivot∈r.originalTree ∧ r.source=some r.pivot ∧
    l≤r.pivot ∧ r.pivot≤hi ∧ l'=r.pivot+1 ∧ t=clip l hi r.originalTree := by
  cases r with
  | idle =>contradiction
  | far =>contradiction
  | own x T m bst has lx xh src shape native =>
    simp [originalTree,pivot,source,ownMatch,src,bst,has,lx,xh]

theorem retiring_data (r : SweepRow hi l l' t u) {y} (h:r.retiringSingle y) :
    r.source≠none ∧ r.pivot<y ∧ y≤hi ∧ y∈r.originalTree ∧
    ∃q,l≤q ∧ q<r.pivot ∧ Adjacent y q (SplayTraversal.Physical.visited r.originalTree r.pivot) := by
  cases r with
  | idle =>contradiction
  | far =>contradiction
  | own x T m bst has lx xh src shape native =>
    obtain ⟨hit,q,lq,qx,mat⟩:=h
    have yr: y∈hitsIn (x+1) hi T x :=
      (native.plan.own_single_partition (lo:=l) native.path bst has (native.tape ▸ hit)).1
    obtain ⟨v,rng⟩:=List.mem_filter.1 yr
    have bounds:x<y ∧ y≤hi:=of_decide_eq_true rng
    simp only [originalTree,pivot,source,ownMatch,Option.map_some,src,Option.getD_some,
      ne_eq,reduceCtorEq,not_false_eq_true,true_and]
    exact ⟨bounds.1,bounds.2,SplayTraversal.Physical.visited_mem v,q,lq,qx,mat⟩
end SweepRow

namespace Sweep
variable {n hi : Nat} (H : Sweep n hi)

def fineOrigin (f : Nat→Nat) (Z : Finset Nat) (y : Nat) :=
  (origin (H.state 0) f y, SplayLaminar.GapProjection.fineColor Z y)

theorem first_release_sites (f : Nat→Nat) (mono:Monotone f) (Z S Y : Finset Nat)
    (external : Y⊆externalNames (H.state 0) f)
    (sites : Finset (Fin n×(Nat×Nat)×Nat)) (key : Fin n×(Nat×Nat)×Nat→Nat)
    (site : ∀e∈sites,key e∈Y ∧ key e∉S ∧ e.2=H.fineOrigin f Z (key e) ∧ (H.step e.1).retiringSingle (key e))
    (reset : ∀i,(H.step i).resetsAt f⊆S)
    (covers : ∀i m,(H.step i).ownMatch=some m→∀z p,(z,some p)∈captured m→f p≠f z→z∈S)
    (sep : ∀i x,(H.step i).source=some x→∀p∈(H.state 0).inorder,∀y∈(H.state 0).inorder,p<x→x<y→f p≠f y) :
    sites.card≤(univ.filter (fun i=>(H.step i).source≠none)).card+2*(palette (H.state 0) f).card+Z.card+2 := by
  let days:=univ.filter (fun i=>(H.step i).source≠none)
  let keys:=(H.state 0).inorder.toFinset
  let packets:=Y.image (H.fineOrigin f Z)
  let w:=fun i=>(H.step i).pivot
  let T:=fun i=>(H.step i).originalTree
  have data (i : Fin n) (di:i∈days):=(H.step i).own_origin_data (mem_filter.1 di).2
  have bill:=SplaySplit.Perturbed.Packet.Retirement.initial_packet_singles sites keys days packets f (H.fineOrigin f Z)
    (fun a=>a.1.1-1) key T w H.cut H.floor_mono
    (fun i di=>(data i di).1) (fun i di=>(data i di).2.1) (fun i di=>(data i di).2.2.2.2.2.1)
    (fun i di p pm y ym _ px xy=>sep i _ (data i di).2.2.1 _ (List.mem_toFinset.1 pm) _ (List.mem_toFinset.1 ym) px xy)
    (by
      intro e em
      obtain ⟨inY,_,label,mark⟩:=site e em
      obtain ⟨own,xy,_,_,mat⟩:=(H.step e.1).retiring_data mark
      exact ⟨mem_filter.2 ⟨mem_univ _,own⟩,mem_image.2 ⟨_,inY,label.symm⟩,label.symm,xy,mat⟩)
    (by
      intro e em p ed lp px
      obtain ⟨_,outside,label,mark⟩:=site e em
      obtain ⟨own,xy,yh,inT,_⟩:=(H.step e.1).retiring_data mark
      obtain ⟨bst,has,src,lx,xh,_,shape⟩:=(H.step e.1).own_origin_data own
      have yclip:key e∈(clip (H.cut e.1.castSucc) hi (T e.1)).inorder:=by
        rw [clip_filter _ bst]
        exact List.mem_filter.2 ⟨mem_iff_mem_toKeyList.1 inT,decide_eq_true ⟨lx.trans xy.le,yh⟩⟩
      have lower:=clip_preserves_interior bst (lx.trans xy.le) yh lp (px.le.trans xh) ed
      have localE:(key e,some p)∈holders none (H.state e.1.castSucc):=by
        rw [shape,←lower]
        exact stored (clip_order _ _ _ bst) none yclip
      obtain ⟨ym,impossible|⟨a,am,pid⟩⟩:=holder_origin _ _ _ _ localE
      · contradiction
      · have pa: p=a:=Option.some.inj pid
        have p0:=((H.inventory _ _).1 (pa ▸ am)).1
        have y0:=((H.inventory _ _).1 ym).1
        have foreign:=sep e.1 _ src p p0 _ y0 px xy
        have old:=H.native_origin f S outside reset covers e.1 bst (lx.trans xy.le) yh lp px xh inT shape foreign ed
        refine ⟨List.mem_toFinset.2 p0,?_⟩
        rw [label]
        simp [fineOrigin,origin,old,boundCode])
  have small:packets.card≤2*(palette (H.state 0) f).card+Z.card+2:=
    protected_packets H.init mono external Z
  change sites.card≤days.card+2*(palette (H.state 0) f).card+Z.card+2
  omega

end Sweep
end
end SplaySplit.Perturbed.Packet

#print axioms SplaySplit.Perturbed.Packet.Sweep.first_release_sites
