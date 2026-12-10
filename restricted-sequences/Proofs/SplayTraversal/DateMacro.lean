import SplayTraversal.DateModel

/-! A priority component in a real post-splay tree is a root with two
spines. Only singleton losing teeth may leave a spine without decreasing
the timestamp. The direction of a spine may be inherited from any ancestor. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary

inductive Tooth (h : Height) (v : Int) : BinaryTree Nat → Prop
  | cold {T : BinaryTree Nat} (below : Cold h v T) : Tooth h v T
  | tied {x : Nat} {l r : BinaryTree Nat} (top : h x=v)
      (left : Cold h v l) (right : Cold h v r) : Tooth h v (.node x l r)

inductive Spine (h : Height) (v : Int) (d : Dir) : BinaryTree Nat → Prop
  | cold {T : BinaryTree Nat} (below : Cold h v T) : Spine h v d T
  | grow {y : Nat} {inside off : BinaryTree Nat} (top : h y=v)
      (follow : Spine h v d inside) (side : Tooth h v off) : Spine h v d (oriented d y inside off)

def Valid (h : Height) : BinaryTree Nat → Prop
  | .nil => True
  | .node k l r => (∃d,Spine h (h k) d l) ∧ (∃d,Spine h (h k) d r) ∧ Valid h l ∧ Valid h r

theorem tooth_spine {h v T} (tooth : Tooth h v T) (d : Dir) : Spine h v d T := by
  cases tooth with
  | cold below => exact .cold below
  | tied top left right =>
    cases d
    · exact Spine.grow (d:=.L) top (.cold left) (.cold right)
    · exact Spine.grow (d:=.R) top (.cold right) (.cold left)

theorem valid_whole {h T S} (ok : Valid h T) (sub : WholeSubtree S T) : Valid h S := by
  induction sub with
  | root => exact ok
  | left _ ih => exact ih ok.2.2.1
  | right _ ih => exact ih ok.2.2.2

private theorem tooth_max {h v T} (tooth : Tooth h v T) : ∀z∈T,h z≤v := by
  cases tooth with
  | cold below => exact fun z m=>(below z m).le
  | tied top left right =>
    intro z m
    rcases mem_node_iff.1 m with eq|ml|mr
    · simpa [eq] using top.le
    · exact (left z ml).le
    · exact (right z mr).le

theorem spine_max {h v d T} (s : Spine h v d T) : ∀z∈T,h z≤v := by
  induction s with
  | cold below => exact fun z m=>(below z m).le
  | grow top _ side ih =>
    intro z m
    cases d <;> simp only [oriented,mem_node_iff] at m <;>
      rcases m with eq|ml|mr <;>
      first | simpa [eq] using top.le | exact ih _ ml | exact ih _ mr |
              exact tooth_max side _ ml | exact tooth_max side _ mr

theorem valid_heap {h T} (ok : Valid h T) : Heap h T := by
  induction T with
  | nil => trivial
  | node k l r il ir =>
    obtain ⟨⟨_,left⟩,⟨_,right⟩,vl,vr⟩:=ok
    exact ⟨spine_max left,spine_max right,il vl,ir vr⟩

theorem cold_congr {h g : Height} {v T} (same : ∀z∈T,h z=g z) (a : Cold h v T) : Cold g v T :=
  fun z m=>(same z m) ▸ a z m

theorem tooth_congr {h g : Height} {v T} (s : Tooth h v T) (eq : ∀z∈T,h z=g z) :
    Tooth g v T := by
  cases s with
  | cold below => exact .cold (cold_congr eq below)
  | tied top l r =>
    exact .tied ((eq _ Mem.here).symm.trans top)
      (cold_congr (fun z m=>eq z (.left m)) l) (cold_congr (fun z m=>eq z (.right m)) r)

theorem spine_congr {h g : Height} {v d T} (s : Spine h v d T) (eq : ∀z∈T,h z=g z) :
    Spine g v d T := by
  induction s with
  | cold below => exact .cold (cold_congr eq below)
  | grow top _ side ih =>
    cases d with
    | L =>
      exact Spine.grow (d:=.L) ((eq _ Mem.here).symm.trans top)
        (ih (fun z m=>eq z (.left m))) (tooth_congr side (fun z m=>eq z (.right m)))
    | R =>
      exact Spine.grow (d:=.R) ((eq _ Mem.here).symm.trans top)
        (ih (fun z m=>eq z (.right m))) (tooth_congr side (fun z m=>eq z (.left m)))

theorem valid_congr {h g : Height} {T} (s : Valid h T) (eq : ∀z∈T,h z=g z) : Valid g T := by
  induction T with
  | nil => trivial
  | node k l r il ir =>
    obtain ⟨⟨d,ls⟩,⟨e,rs⟩,lv,rv⟩:=s
    have el : ∀z∈l,h z=g z:=fun z m=>eq z (.left m)
    have er : ∀z∈r,h z=g z:=fun z m=>eq z (.right m)
    have head:=eq k Mem.here
    exact ⟨⟨d,head ▸ spine_congr ls el⟩,⟨e,head ▸ spine_congr rs er⟩,il lv el,ir rv er⟩

/-- Old payloads keep their validity and are strictly colder than the new group. -/
def Payload (h : Height) (v : Int) (T : BinaryTree Nat) := Cold h v T ∧ Valid h T

def GroupOK (h : Height) (v : Int) : Group Nat → Prop
  | .single k off => h k=v ∧ Payload h v off
  | .paired k a j b => h k=v ∧ h j=v ∧ Payload h v a ∧ Payload h v b

private theorem put (h : Height) (v : Int) (d : Dir) (k : Nat) (inside off : BinaryTree Nat)
    (fresh : h k=v) (arm : Spine h v d inside ∧ Valid h inside)
    (side : Tooth h v off ∧ Valid h off) :
    Spine h v d (oriented d k inside off) ∧ Valid h (oriented d k inside off) := by
  refine ⟨.grow fresh arm.1 side.1,?_⟩
  cases d with
  | L => exact ⟨⟨.L,fresh ▸ arm.1⟩,⟨.L,fresh ▸ tooth_spine side.1 .L⟩,arm.2,side.2⟩
  | R => exact ⟨⟨.R,fresh ▸ tooth_spine side.1 .R⟩,⟨.R,fresh ▸ arm.1⟩,side.2,arm.2⟩

theorem place_valid {h v d t g} (arm : Spine h v d t ∧ Valid h t) (group : GroupOK h v g) :
    Spine h v d (place d t g) ∧ Valid h (place d t g) := by
  cases g with
  | single k off => exact put h v d _ _ _ group.1 arm ⟨.cold group.2.1,group.2.2⟩
  | paired k a j b =>
    obtain ⟨top,tip,left,right⟩:=group
    have leaf : Tooth h v (oriented d j a b) := by
      cases d
      · exact .tied tip left.1 right.1
      · exact .tied tip right.1 left.1
    have valid := (put h v d j a b tip ⟨.cold left.1,left.2⟩ ⟨.cold right.1,right.2⟩).2
    exact put h v d k _ _ top arm ⟨leaf,valid⟩

theorem fold_valid {h v} (d : Dir) (gs : List (Group Nat)) (t : BinaryTree Nat)
    (arm : Spine h v d t ∧ Valid h t) (groups : ∀g∈gs,GroupOK h v g) :
    Spine h v d (gs.foldl (place d) t) ∧ Valid h (gs.foldl (place d) t) := by
  induction gs generalizing t with
  | nil => exact arm
  | cons g gs ih => exact ih _ (place_valid arm (groups _ (.head _))) (fun a m=>groups a (.tail _ m))

end SplayTraversal.Physical.Date
