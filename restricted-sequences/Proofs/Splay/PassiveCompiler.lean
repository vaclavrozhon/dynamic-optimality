import Splay.PassiveClock
import Splay.PassiveLinear
import Splay.RelaxedCompiler

/-! Compiling histories with passive minimum splices preserves the fixed
defect bound at every nonempty match, including auxiliary setup rows. -/
namespace DequeSplay.Relaxed
open DequeSplay.Tree Forest RightCompiler RootPreparation

inductive PassiveRow (q : Nat) : Tree→Tree→Nat→Prop
  | normal {a b f} (row : Row q a b f) : PassiveRow q a b f
  | retire (m : NearMatch) (empty : m.pairs=0) : PassiveRow q m.before m.after 0

inductive PassiveHistory (q : Nat) : Tree→Tree→Nat→Nat→Prop
  | nil (s : Tree) : PassiveHistory q s s 0 0
  | cons {s t u n f g} : PassiveRow q s t f→PassiveHistory q t u n g→PassiveHistory q s u (n+1) (f+g)

theorem PassiveRow.size {q s t f} (r : PassiveRow q s t f) : t.inorder.length ≤ s.inorder.length := by
  cases r with
  | normal h=>exact h.size
  | retire m _=>simp [m.inorder]

theorem NearMatch.singles_le_size (m : NearMatch) : m.singles ≤ m.before.inorder.length := by
  induction m <;> simp [NearMatch.before,Tree.inorder,NearMatch.singles] <;> omega

theorem PassiveRow.compile {q s t f} (r : PassiveRow q s t f) (pos : 1≤q) (p : Nat)
    (cap : 2*s.inorder.length+q≤p) :
    ∃w,Run p (raised p s) w (raised p t) ∧ (∀e∈w,e.Paid q) ∧ f≤fees w ∧
      w.length+8*rightDepth t≤8*rightDepth s+(4*q+10) := by
  cases r with
  | normal h =>
    obtain ⟨w,run,_,paid,short⟩:=h.compile pos p cap
    exact ⟨w,run.widen (by omega),fun e me=>Event.paid_of_legal (run.event_legal me),paid,short⟩
  | retire m empty =>
    let v:=m.raise p
    have legal : (Event.near v).Legal p :=
      by
      change v.singles≤p
      rw [show v.singles=m.singles from m.raise_singles ..]
      exact m.singles_le_size.trans (by omega)
    have run : Run p v.before [.near v] v.after := .cons legal (.nil _)
    refine ⟨[.near v],by simpa [v] using run,?_,Nat.zero_le _,?_⟩
    · intro e me non
      obtain rfl:=List.mem_singleton.mp me
      have len : (Event.near v).links.length=0 := by simp [Event.links,v,empty]
      exact (non (List.length_eq_zero_iff.mp len)).elim
    · have depth:=m.depth
      simp only [List.length_singleton];omega

theorem PassiveHistory.compile {q s t n fee} (h : PassiveHistory q s t n fee) (pos : 1≤q) (p : Nat)
    (cap : 2*s.inorder.length+q≤p) :
    ∃w,Run p (raised p s) w (raised p t) ∧ (∀e∈w,e.Paid q) ∧ fee≤fees w ∧
      w.length+8*rightDepth t≤8*rightDepth s+(4*q+10)*n := by
  induction h with
  | nil=>exact ⟨[],.nil _,by simp,Nat.zero_le _,by simp⟩
  | cons row _ ih=>
    obtain ⟨u,r,pr,fr,lr⟩:=row.compile pos p cap
    obtain ⟨v,t,pt,ft,lt⟩:=ih (by have := row.size;omega)
    refine ⟨u++v,r.append t,fun e m=>(List.mem_append.mp m).elim (pr _) (pt _),?_,?_⟩
    · rw [fees_append];omega
    · rw [List.length_append,Nat.mul_add];omega

theorem PassiveHistory.to_trace {q s n fee} (h : PassiveHistory q s .nil n fee) (ord : s.Ordered) (pos : 1≤q) :
    ∃κ,∃H:Trace κ,H.PaidWidth q ∧ H.n≤10*s.inorder.length+(4*q+10)*n ∧ fee≤H.cost := by
  let p:=2*s.inorder.length+q
  obtain ⟨w,run,per,paid,size⟩:=h.compile pos p (Nat.le_refl _)
  have sorted : (raised p s).Ordered := by
    change (raised p s).inorder.Pairwise (·<·)
    rw [inorder_raised,List.pairwise_map]
    exact ord.imp (by intro a b hab;omega)
  obtain ⟨v,prep,setup,_,short⟩:=RootPreparation.exists_run (raised p s) sorted
  obtain ⟨dur,begin,ops,_⟩:=of_native pos prep
  have len:=congrArg List.length ops
  rw [List.length_map] at len
  rw [inorder_raised,List.length_map] at short
  have depth:=depth_le s
  change Run p (raised p s) w .nil at run
  have qp : q≤p := by dsimp [p];omega
  obtain ⟨H,clock,work,positive⟩ := ((begin.widen qp).append run).dated_paid
    (q:=q) (fun e m=>(List.mem_append.mp m).elim (fun a=>Event.paid_of_legal (begin.event_legal a)) (per _))
  rw [List.length_append] at clock
  rw [fees_append] at work
  refine ⟨p,H,positive,?_,by omega⟩
  omega

theorem PassiveHistory.linear (q : Nat) (pos : 1≤q) : ∃C,∀ {s n f},
    PassiveHistory q s .nil n f→s.Ordered→f≤C*(s.inorder.length+n) := by
  obtain ⟨C,work⟩:=Trace.passive_matching_linear q
  refine ⟨C*(4*q+10),fun {s n f} h ord=>?_⟩
  obtain ⟨κ,H,w,size,fee⟩:=h.to_trace ord pos
  have one := (fee.trans (work κ H w)).trans (Nat.mul_le_mul_left C size)
  apply one.trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add]
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_right _ (show 10≤4*q+10 by omega)
end DequeSplay.Relaxed
