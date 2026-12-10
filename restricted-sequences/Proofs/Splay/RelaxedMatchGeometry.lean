import Splay.Relaxed
import Splay.NeighborDurable

/-! An arbitrary disjoint ordered matching preserves old subtrees and
adds exactly its named pairs. No estimate here depends on the hole bound. -/
namespace DequeSplay.Relaxed.SpineMatch
open Forest

theorem links_inputs (m : SpineMatch) (p z : Nat) (h : (p,z)∈m.links) :
    p∈m.before.roots ∧ z∈m.before.roots := by
  induction m with
  | done => simp [links] at h
  | single x X m ih => exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩
  | pair x X y Y m ih =>
    rcases List.mem_cons.mp h with same|old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      simp [before,roots]
    · have hs := ih old
      simp [before,roots,hs.1,hs.2]

theorem roots_after (m : SpineMatch) (x : Nat) (h : x∈m.after.roots) : x∈m.before.roots := by
  induction m with
  | done => exact h
  | single a A m ih =>
    rcases List.mem_cons.mp h with same|rest
    · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons_of_mem _ (ih rest)
  | pair a A b B m ih =>
    rcases List.mem_cons.mp h with same|rest
    · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih rest))

theorem edges_after (m : SpineMatch) (x y : Nat) :
    (x,y)∈m.after.edges ↔ (x,y)∈m.before.edges ∨ (x,y)∈m.links := by
  induction m with
  | done => simp [after,before,links,edges]
  | single a A m ih => simp [after,before,links,edges,ih]; grind
  | pair a A b B m ih =>
    simp only [after,before,links,edges,edges_append,roots_append,one,roots,
      List.map_append,List.map_cons,List.map_nil,List.append_nil,List.mem_append,List.mem_cons,
      ih,Prod.mk.injEq]
    grind

theorem extends_children (m : SpineMatch) {p : Nat} {P : Forest} (inside : m.before.Has p P) :
    ∃extra,m.after.Has p (P++extra) := by
  induction m with
  | done => simp [before] at inside
  | single x X m ih =>
    simp only [before,has_cons] at inside
    rcases inside with same|inner|later
    · exact ⟨.nil,by simp [after,same]⟩
    · exact ⟨.nil,by simp [after,inner]⟩
    · obtain ⟨E,ok⟩:=ih later; exact ⟨E,by simp [after,ok]⟩
  | pair x X y Y m ih =>
    simp only [before,has_cons] at inside
    rcases inside with ⟨rfl,rfl⟩|h|⟨rfl,rfl⟩|h|h
    · exact ⟨one y Y,by simp [after]⟩
    · exact ⟨.nil,by simp [after,h]⟩
    · exact ⟨.nil,by simp [after]⟩
    · exact ⟨.nil,by simp [after,h]⟩
    · obtain ⟨E,ok⟩:=ih h; exact ⟨E,by simp [after,ok]⟩

theorem consecutive (m : SpineMatch) {p z} (h : (p,z)∈m.links) : m.before.Consecutive p z := by
  induction m with
  | done => simp [links] at h
  | single x X m ih =>
    obtain ⟨pre,P,Z,post,eq⟩:=ih h
    exact ⟨cons x X pre,P,Z,post,by simp [before,eq]⟩
  | pair x X y Y m ih =>
    rcases List.mem_cons.mp h with head|tail
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj head
      exact ⟨.nil,X,Y,m.before,rfl⟩
    · obtain ⟨pre,P,Z,post,eq⟩:=ih tail
      exact ⟨cons x X (cons y Y pre),P,Z,post,by simp [before,eq]⟩

end DequeSplay.Relaxed.SpineMatch
