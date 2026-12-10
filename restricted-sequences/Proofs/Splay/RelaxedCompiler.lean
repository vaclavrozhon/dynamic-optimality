import Splay.RelaxedRaw
import Splay.CompilerHistory

/-! Exact compilation of bounded-gap near rows and opposite right-spine
matching prefixes. The number of opposite pairs is paid by the drop in
right-spine length. The initial ordered tree is prepared by real operations. -/
namespace DequeSplay.Relaxed
open Tree Forest RightCompiler RootPreparation

inductive Row (q : Nat) : Tree→Tree→Nat→Prop
  | quiet (t : Tree) : Row q t t 0
  | near (m : NearMatch) (cap : m.singles≤q) : Row q m.before m.after m.pairs
  | matchTail (a : Nat) (A : Tree) (m : Matching) (cap : m.volume≤2*m.pairs+q) :
      Row q (.node a A m.before) (.node a A m.after) 0
  | matchRoot (a b : Nat) (A B : Tree) (m : Matching) (cap : m.volume≤2*(m.pairs+1)+q) :
      Row q (.node a A (.node b B m.before)) (.node b (.node a A B) m.after) 0

inductive History (q : Nat) : Tree→Tree→Nat→Nat→Prop
  | nil (s : Tree) : History q s s 0 0
  | cons {s t u n f g} : Row q s t f→History q t u n g→History q s u (n+1) (f+g)

theorem Row.size {q s t f} (r : Row q s t f) : t.inorder.length≤s.inorder.length := by
  cases r with
  | quiet=>exact Nat.le_refl _
  | near m _=>simp [m.inorder]
  | matchTail a A m _=>simp [inorder,m.after_keys]
  | matchRoot a b A B m _=>simp [inorder,m.after_keys]

private theorem pure_match (m : Matching) (b a x : Nat) : Op.pushMax x∉m.compile b a := by
  induction m generalizing a <;> simp_all [Matching.compile]

def OnlyMin (w : List Event) := ∀x,Op.pushMax x∉w.map Event.op
theorem OnlyMin.append {w v : List Event} (a : OnlyMin w) (b : OnlyMin v) : OnlyMin (w++v) := by
  intro x; simp [a x,b x]

/-- The tree offset only supplies an auxiliary name pool. Actual time
counts distinct lifetimes rather than the numerical values of these names. -/
theorem Row.compile {q s t fee} (h : Row q s t fee) (pos : 1≤q) (p : Nat)
    (cap : 2*s.inorder.length+q≤p) :
    ∃w,Run q (raised p s) w (raised p t) ∧ OnlyMin w ∧ fee≤fees w ∧
      w.length+8*rightDepth t≤8*rightDepth s+(4*q+10) := by
  cases h with
  | quiet t=>exact ⟨[],.nil _,by simp [OnlyMin],Nat.zero_le _,by simp⟩
  | near m ok=>
    let v:=m.raise p
    have leg : (Event.near v).Legal q := by simpa [Event.Legal,v] using ok
    have run : Run q v.before [.near v] v.after := .cons leg (.nil _)
    have keep := m.depth
    refine ⟨[.near v],by simpa [v] using run,by simp [OnlyMin,Event.op],?_,by simp;omega⟩
    simp [fees,Event.links,v]
  | matchTail a A m bound=>
    let v:=m.raise p
    have depth := depth_le (.node a A m.before)
    have drops:=m.drops
    have enough : m.volume≤p := by simp [rightDepth] at depth;omega
    have fresh := (above_raised p (.node a A m.before)).lower enough
    have raw := v.compiled 0 (p+a) (raised p A) (by simpa [v,raised] using fresh)
    obtain ⟨w,run,ops,_⟩:=of_native pos raw
    have len := congrArg List.length ops
    simp only [List.length_map,Matching.length_compile,Matching.volume_raise,v] at len
    refine ⟨w,by simpa [v,raised] using run,fun x=>ops ▸ pure_match v _ _ x,Nat.zero_le _,?_⟩
    simp only [rightDepth];omega
  | matchRoot a b A B m bound=>
    let v:=m.raise p
    have depth := depth_le (.node a A (.node b B m.before))
    have drops:=m.drops
    have enough : m.volume≤p := by simp [rightDepth] at depth;omega
    have fresh := (above_raised p (.node a A (.node b B m.before))).lower enough
    have raw := v.root_pair 0 (p+a) (p+b) (raised p A) (raised p B) (by simpa [v,raised] using fresh)
    obtain ⟨w,run,ops,_⟩:=of_native pos raw
    have len:=congrArg List.length ops
    simp only [List.length_map,List.length_cons,Matching.length_compile,Matching.volume_raise,v] at len
    refine ⟨w,by simpa [v,raised] using run,?_,Nat.zero_le _,?_⟩
    · intro x; rw [ops];simp [pure_match]
    · simp only [rightDepth];omega

theorem History.compile {q s t n fee} (h : History q s t n fee) (pos : 1≤q) (p : Nat)
    (cap : 2*s.inorder.length+q≤p) :
    ∃w,Run q (raised p s) w (raised p t) ∧ OnlyMin w ∧ fee≤fees w ∧
      w.length+8*rightDepth t≤8*rightDepth s+(4*q+10)*n := by
  induction h with
  | nil t=>exact ⟨[],.nil _,by simp [OnlyMin],Nat.zero_le _,by simp⟩
  | cons row _ ih=>
    obtain ⟨u,r,pr,fr,lr⟩:=row.compile pos p cap
    obtain ⟨v,t,pt,ft,lt⟩:=ih (by have := row.size;omega)
    refine ⟨u++v,r.append t,pr.append pt,?_,?_⟩
    · rw [fees_append];omega
    · rw [List.length_append,Nat.mul_add];omega

/-- Conditional endpoint for two fixed path arms. Only the initial labels and
the actual number of physical operations enter the source side. -/
theorem History.emptying {q s n fee} (h : History q s .nil n fee) (ord : s.Ordered) (pos : 1≤q) :
    ∃w,Run q .nil w .nil ∧ OnlyMin w ∧ fee≤fees w ∧
      w.length≤10*s.inorder.length+(4*q+10)*n := by
  let p:=2*s.inorder.length+q
  obtain ⟨w,run,pure,paid,size⟩:=h.compile pos p (Nat.le_refl _)
  have sorted : (raised p s).Ordered := by
    change (raised p s).inorder.Pairwise (·<·)
    rw [inorder_raised,List.pairwise_map]
    exact ord.imp (by intro a b hab;omega)
  obtain ⟨v,prep,setup,_,short⟩:=RootPreparation.exists_run (raised p s) sorted
  obtain ⟨dates,begin,ops,_⟩:=of_native pos prep
  have only : OnlyMin dates := by intro x; rw [ops]; exact setup (.pushMax x)
  have len := congrArg List.length ops
  rw [List.length_map] at len
  rw [inorder_raised,List.length_map] at short
  have depth := depth_le s
  refine ⟨dates++w,begin.append run,only.append pure,?_,?_⟩
  · rw [fees_append];omega
  · rw [List.length_append];omega

end DequeSplay.Relaxed
