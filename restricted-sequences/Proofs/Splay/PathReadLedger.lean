import Splay.PathLedger

/-! Re-admitting a boundary immediately after its virtual removal is an
ordinary minimum insertion. The old numerical key can be reused; the suffix
clock assigns its new lifetime a fresh chronological death date. -/
namespace DequeSplay.StaticPath
open Relaxed RootPreparation RightCompiler Tree

inductive ReadRow (q : Nat) : Tree→Tree→Nat→Prop
  | normal {s t fee} : Relaxed.Row q s t fee→ReadRow q s t fee
  | push (x : Nat) (s : Tree) (fresh : ∀y∈s.inorder,x<y) : ReadRow q s (.node x .nil s) 0

inductive ReadHistory (q : Nat) : Tree→Tree→Nat→Nat→Prop
  | nil (s : Tree) : ReadHistory q s s 0 0
  | cons {s t u n f g} : ReadRow q s t f→ReadHistory q t u n g→ReadHistory q s u (n+1) (f+g)

theorem ReadRow.size {q s t f} (r : ReadRow q s t f) : t.inorder.length≤s.inorder.length+1 := by
  cases r with
  | normal r=>have := r.size;omega
  | push x s fresh=>simp [inorder]

private theorem ReadRow.compile {q s t fee} (h : ReadRow q s t fee) (pos : 1≤q) (p : Nat)
    (cap : 2*s.inorder.length+q≤p) :
    ∃w,Relaxed.Run q (raised p s) w (raised p t) ∧ Relaxed.OnlyMin w ∧ fee≤Relaxed.fees w ∧
      w.length+8*rightDepth t≤8*rightDepth s+(4*q+10) := by
  cases h with
  | normal h=>exact h.compile pos p cap
  | push x s small=>
    have below : ∀v∈(raised p s).inorder,p+x<v := by
      intro v mv
      rw [inorder_raised] at mv
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp mv
      have:=small y hy;omega
    let op:=Op.push (p+x)
    let e:=Relaxed.Event.native (raised p s) op
    have legal : e.Legal q := ⟨pos,NativeStep.push below⟩
    exact ⟨[e],.cons legal (.nil _),by simp [Relaxed.OnlyMin,e,op,Relaxed.Event.op],Nat.zero_le _,by simp [rightDepth];omega⟩

private theorem ReadHistory.compile {q s t n fee} (h : ReadHistory q s t n fee) (pos : 1≤q) (p : Nat)
    (cap : 2*(s.inorder.length+n)+q≤p) :
    ∃w,Relaxed.Run q (raised p s) w (raised p t) ∧ Relaxed.OnlyMin w ∧ fee≤Relaxed.fees w ∧
      w.length+8*rightDepth t≤8*rightDepth s+(4*q+10)*n := by
  induction h with
  | nil t=>exact ⟨[],.nil _,by simp [Relaxed.OnlyMin],Nat.zero_le _,by simp⟩
  | cons row _ ih=>
    obtain ⟨u,r,pr,fr,lr⟩:=row.compile pos p (by omega)
    obtain ⟨v,t,pt,ft,lt⟩:=ih (by have := row.size;omega)
    refine ⟨u++v,r.append t,pr.append pt,?_,?_⟩
    · rw [Relaxed.fees_append];omega
    · rw [List.length_append,Nat.mul_add];omega

theorem ReadHistory.to_trace {q s n fee} (h : ReadHistory q s .nil n fee)
    (ord : s.Ordered) (pos : 1≤q) :
    ∃H : Relaxed.Trace q,H.n≤10*s.inorder.length+(4*q+10)*n ∧ fee≤H.cost ∧
      ∀t<H.n,∀x,H.op t≠.pushMax x := by
  let p:=2*(s.inorder.length+n)+q
  obtain ⟨w,run,pure,paid,size⟩:=h.compile pos p (Nat.le_refl _)
  have sorted : (raised p s).Ordered := by
    change (raised p s).inorder.Pairwise (·<·)
    rw [inorder_raised,List.pairwise_map]
    exact ord.imp (by intro a b hab;omega)
  obtain ⟨v,prep,setup,_,short⟩:=RootPreparation.exists_run (raised p s) sorted
  obtain ⟨d,begin,ops,_⟩:=Relaxed.of_native pos prep
  have only : Relaxed.OnlyMin d := by intro x; rw [ops];exact setup (.pushMax x)
  have len := congrArg List.length ops
  rw [List.length_map] at len
  rw [inorder_raised,List.length_map] at short
  have depth := depth_le s
  obtain ⟨H,hn,hc,noMax⟩:=(begin.append run).dated_min (only.append pure)
  rw [List.length_append] at hn
  rw [Relaxed.fees_append] at hc
  exact ⟨H,by omega,by omega,noMax⟩

inductive ReadLedger (q C : Nat) : Tree→Tree→Nat→Nat→Prop
  | nil : ReadLedger q C .nil .nil 0 0
  | cons {l l' r r' : Tree} {f g v n w : Nat} :
      ReadRow q l l' f → ReadRow q r r' g →
      v+2*(rightDepth l'+rightDepth r')≤2*(f+g)+2*(rightDepth l+rightDepth r)+C →
      ReadLedger q C l' r' n w → ReadLedger q C l r (n+1) (v+w)

theorem ReadLedger.histories {q C l r n visits} (h : ReadLedger q C l r n visits) :
    ∃f g,ReadHistory q l .nil n f ∧ ReadHistory q r .nil n g ∧
      visits≤2*(f+g)+2*(rightDepth l+rightDepth r)+C*n := by
  induction h with
  | nil=>exact ⟨0,0,.nil _,.nil _,Nat.zero_le _⟩
  | cons left right bill _ ih=>
    obtain ⟨f,g,tl,tr,rem⟩:=ih
    refine ⟨_,_,.cons left tl,.cons right tr,?_⟩
    simp only [Nat.mul_add,Nat.mul_one] at *;omega

theorem ReadLedger.to_traces {q C l r n visits} (h : ReadLedger q C l r n visits)
    (ol : l.Ordered) (orr : r.Ordered) (pos : 1≤q) :
    ∃L R : Relaxed.Trace q,
      L.n+R.n≤10*(l.inorder.length+r.inorder.length)+2*(4*q+10)*n ∧
      visits≤2*(L.cost+R.cost)+2*(l.inorder.length+r.inorder.length)+C*n ∧
      (∀t<L.n,∀x,L.op t≠.pushMax x) ∧ (∀t<R.n,∀x,R.op t≠.pushMax x) := by
  obtain ⟨f,g,sl,sr,bill⟩:=h.histories
  obtain ⟨L,ln,lp,lm⟩:=sl.to_trace ol pos
  obtain ⟨R,rn,rp,rm⟩:=sr.to_trace orr pos
  refine ⟨L,R,?_,?_,lm,rm⟩
  · rw [Nat.mul_assoc];omega
  · have := depth_le l;have := depth_le r;omega

end DequeSplay.StaticPath
