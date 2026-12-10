import Splay.RelaxedTail

/-! The tail-sensitive bound on the actual clocked ordered-forest execution.
The hole count is read off the supplied physical spine and chosen links. -/
namespace DequeSplay.Relaxed
open DequeSplay.Tree Forest

namespace SpineMatch

/-- Add the outer matching groups, starting with a fixed lower part. -/
def wrap (m : SpineMatch) (a : NearMatch) : NearMatch :=
  match m with
  | .done => a
  | .single x X rest => rest.wrap (.single x X.tree a)
  | .pair x X y Y rest => rest.wrap (.pair y Y.tree x X.tree a)

theorem wrap_before (m : SpineMatch) (a : NearMatch) :
    (m.wrap a).before=m.before.build a.before := by
  induction m generalizing a <;> simp_all [wrap,before,NearMatch.before,build,tree]

theorem wrap_after (m : SpineMatch) (a : NearMatch) :
    (m.wrap a).after=m.after.build a.after := by
  induction m generalizing a <;> simp_all [wrap,after,NearMatch.after,build,tree]

theorem wrap_links (m : SpineMatch) (a : NearMatch) :
    (m.wrap a).spine.links=a.spine.links++m.links := by
  induction m generalizing a <;> simp_all [wrap,NearMatch.spine,links,List.append_assoc]

theorem wrap_singletons (m : SpineMatch) (a : NearMatch) :
    (m.wrap a).singles=a.singles+m.singles := by
  induction m generalizing a <;> simp_all [wrap,NearMatch.singles,singles] <;> omega

theorem match_width (m : SpineMatch) :
    m.before.roots.length=2*m.links.length+m.singles := by
  induction m <;> simp_all [before,roots,links,singles] <;> omega
end SpineMatch

/-- Defined on empty/nonremoval operations as well. -/
def dateDefect (a : Forest) (o : Op) (L : List (Nat×Nat)) :=
  match o with
  | .pop _ => a.roots.length-1-2*L.length
  | _ => 0

theorem Step.reify {q t s a L b} (st : Step q t s a L b) :
    ∃e:Event,e.Legal (q+1) ∧ e.before=s.tree ∧ e.after=b.tree ∧ e.links=L ∧
      e.defects=dateDefect s a L := by
  cases st with
  | push x s _ cuts =>
    let ev:=Event.native s.tree (.push x)
    refine ⟨ev,⟨by omega,NativeStep.push (fun y m=>cuts y (by simpa using m))⟩,rfl,?_,rfl,rfl⟩
    rfl
  | pushMax x s _ high =>
    let ev:=Event.native s.tree (.pushMax x)
    refine ⟨ev,⟨by omega,NativeStep.pushMax (fun y m=>high y (by simpa using m))⟩,rfl,?_,rfl,rfl⟩
    simp [ev,Event.after,Tree.applyOp,tree,build]
  | shift pre K Y p y =>
    let src:=pre++one p (K++one y Y)
    let ev:=Event.native src.tree (.shift y)
    have input : src.tree=.node p pre.tree (.node y K.tree Y.tree) := by simp [src,tree]
    refine ⟨ev,⟨by omega,?_⟩,rfl,?_,rfl,rfl⟩
    · change NativeStep src.tree (.shift y) (src.tree.applyOp (.shift y))
      rw [input];exact .shift .. 
    · change src.tree.applyOp (.shift y)=_
      rw [input];simp [Tree.applyOp,Tree.shift,tree]
  | pop K m bound =>
    let a:=NearMatch.source t K.tree
    let ev:=Event.near (m.wrap a)
    refine ⟨ev,?_,?_,?_,?_,?_⟩
    · change (m.wrap a).singles≤q+1
      rw [m.wrap_singletons];change 0+m.singles≤q+1;omega
    · change (m.wrap a).before=_
      rw [m.wrap_before];rfl
    · change (m.wrap a).after=_
      rw [m.wrap_after];simp [a,NearMatch.after,tree]
    · change (m.wrap a).spine.links=_
      rw [m.wrap_links];rfl
    · change (m.wrap a).singles=dateDefect _ (.pop t) _
      have width:=m.match_width
      simp [m.wrap_singletons,a,NearMatch.singles,dateDefect,roots,width]

namespace Trace

def holes {q} (H : Trace q) (t : Nat) := dateDefect (H.atTime t) (H.op t) (H.pairs t)

def exceptionalMass {q} (H : Trace q) (K : Nat) :=
  ((List.range H.n).map (fun i=>if K<H.holes i then (H.atTime i).labels.length else 0)).sum

private noncomputable def eventAt {q} (H : Trace q) (i : Nat) : Event :=
  if v:i<H.n then Classical.choose ((H.step i v).reify) else .native .nil (.push 0)

private theorem event_spec {q} (H : Trace q) {i : Nat} (v : i<H.n) :
    let e:=H.eventAt i
    e.Legal (q+1) ∧ e.before=(H.atTime i).tree ∧ e.after=(H.atTime (i+1)).tree ∧
      e.links=H.pairs i ∧ e.defects=H.holes i := by
  simpa [eventAt,v,holes] using Classical.choose_spec ((H.step i v).reify)

private theorem event_run {q} (H : Trace q) (i : Nat) (v : i≤H.n) :
    Run (q+1) .nil ((List.range i).map H.eventAt) (H.atTime i).tree := by
  induction i with
  | zero => simpa [H.start,tree,build] using (Run.nil (q:=q+1) Tree.nil)
  | succ i ih =>
    obtain ⟨legal,first,last,_,_⟩:=H.event_spec (show i<H.n by omega)
    have one : Run (q+1) (H.atTime i).tree [H.eventAt i] (H.atTime (i+1)).tree := by
      rw [←first,←last];exact .cons legal (.nil _)
    simpa [List.range_succ] using (ih (by omega)).append one

theorem reified {q} (H : Trace q) (K : Nat) : ∃w : List Event,
    Run (q+1) .nil w .nil ∧ w.length=H.n ∧ fees w=H.cost ∧ tailMass K w=H.exceptionalMass K := by
  let w:=(List.range H.n).map H.eventAt
  refine ⟨w,by simpa [w,H.finish,tree,build] using H.event_run H.n le_rfl,by simp [w],?_,?_⟩
  · unfold fees cost
    simp only [w,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t mem
    simp only [Function.comp_apply,(H.event_spec (List.mem_range.mp mem)).2.2.2.1]
  · unfold tailMass exceptionalMass
    simp only [w,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t mem
    have e:=H.event_spec (List.mem_range.mp mem)
    simp [Function.comp_apply,e.2.1,e.2.2.2.2]

theorem tail_sensitive_linear (K : Nat) (pos : 1≤K) : ∃C:Nat,∀{q} (H : Trace q),
    H.cost≤C*(H.n+4*H.exceptionalMass K) := by
  obtain ⟨C,uniform⟩:=Relaxed.tail_sensitive_linear K pos
  refine ⟨C,?_⟩
  intro q H
  obtain ⟨w,run,len,fee,mass⟩:=H.reified K
  have all:=uniform run (show Tree.nil.Ordered by simp [Tree.Ordered,inorder])
  simpa only [fee,len,mass,inorder,List.length_nil,Nat.mul_zero,Nat.add_zero] using all

end Trace
end DequeSplay.Relaxed
