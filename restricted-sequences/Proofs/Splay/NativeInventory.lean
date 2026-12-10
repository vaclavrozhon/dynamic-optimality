import Splay.CompilerNative

/-! Order and inventory of actual native states, including arbitrary reuse
of a raw name after its preceding lifetime has ended. -/
namespace DequeSplay
open Forest

namespace Forest

def rename (f : Nat→Nat) : Forest→Forest
  | .nil => .nil
  | .cons x C r => .cons (f x) (C.rename f) (r.rename f)

@[simp] theorem rename_append (f : Nat→Nat) (a b : Forest) :
    (a++b).rename f = a.rename f ++ b.rename f := by
  induction a <;> simp_all [rename]

@[simp] theorem rename_one (f : Nat→Nat) (x : Nat) (C : Forest) :
    (one x C).rename f = one (f x) (C.rename f) := rfl

@[simp] theorem rename_labels (f : Nat→Nat) (s : Forest) :
    (s.rename f).labels=s.labels.map f := by
  induction s <;> simp_all [labels,rename]

@[simp] theorem rename_roots (f : Nat→Nat) (s : Forest) :
    (s.rename f).roots=s.roots.map f := by
  induction s <;> simp_all [roots,rename]

@[simp] theorem rename_pairs (f : Nat→Nat) (s : Forest) :
    (s.rename f).pairOff=s.pairOff.rename f := by
  induction s using pairOff.induct <;> simp_all [pairOff,rename,one]

@[simp] theorem rename_links (f : Nat→Nat) (s : Forest) :
    (s.rename f).links=s.links.map (fun p=>(f p.1,f p.2)) := by
  induction s using pairOff.induct <;> simp_all [links,rename]

theorem rename_congr {f g : Nat→Nat} (s : Forest) (eq : ∀x∈s.labels,f x=g x) :
    s.rename f=s.rename g := by
  induction s with
  | nil => rfl
  | cons x C rest ih jh =>
    have atX := eq x (by simp [labels])
    have hC := ih (fun y m=>eq y (by simp [labels,m]))
    have hr := jh (fun y m=>eq y (by simp [labels,m]))
    simp only [rename,atX,hC,hr]

end Forest
namespace Tree

theorem inorder_of_node_ne (x : Nat) (l r : Tree) : (node x l r).inorder≠[] := by simp [inorder]

theorem minKey_inorder (t : Tree) : t.minKey=t.inorder.head? := by
  induction t with
  | nil => simp [minKey,inorder]
  | node x l r ih _ =>
    cases l with
    | nil => simp [minKey,inorder]
    | node a A B =>
      rw [minKey,inorder]
      change (node a A B).minKey = ((node a A B).inorder ++ x::r.inorder).head?
      rw [ih]; cases eq : (node a A B).inorder with
      | nil => exact (inorder_of_node_ne a A B eq).elim
      | cons => rfl

theorem min_pop_inorder {t : Tree} {x : Nat} (m : t.minKey=some x) :
    t.inorder=x::t.pop.inorder := by
  have forestLaw : ∀s : Forest, s.labels.head?=some x →
      s.labels=x::s.pop.labels := by
    intro s h
    cases s with
    | nil => simp [labels] at h
    | cons k C rest =>
      simp only [labels,List.head?_cons,Option.some.injEq] at h
      subst k
      simp [labels,pop]
  rw [minKey_inorder,←encode_labels] at m
  have law := forestLaw (encode t) m
  rw [←tree_inorder (encode t).pop,tree_pop,tree_encode,encode_labels] at law
  exact law

def Ordered (t : Tree) := t.inorder.Pairwise (·<·)

def applyOp (t : Tree) : Op → Tree
  | .push x => .node x .nil t
  | .pushMax x => .node x t .nil
  | .shift _ => t.shift
  | .pop _ => t.pop

end Tree

namespace NativeStep

theorem eval {s t : Tree} {op : Op} (h : NativeStep s op t) : s.applyOp op=t := by cases h <;> rfl

theorem ordered {s t : Tree} {op : Op} (h : NativeStep s op t) (ord : s.Ordered) : t.Ordered := by
  cases h with
  | push small => exact List.pairwise_cons.mpr ⟨small,ord⟩
  | pushMax big =>
    change (_++[_]).Pairwise _
    exact List.pairwise_append.mpr ⟨ord,by simp,fun a ma b mb=>by simpa using (List.mem_singleton.mp mb) ▸ big a ma⟩
  | shift => simpa only [Tree.Ordered,Tree.inorder,List.append_assoc,List.cons_append] using ord
  | pop m =>
    have d := Tree.min_pop_inorder m
    unfold Tree.Ordered at ord
    rw [d] at ord
    exact (List.pairwise_cons.mp ord).2

end NativeStep

def Op.rename (f : Nat → Nat) : Op→Op
  | .push x => .push (f x)
  | .pushMax x => .pushMax (f x)
  | .shift x => .shift (f x)
  | .pop x => .pop (f x)

end DequeSplay

