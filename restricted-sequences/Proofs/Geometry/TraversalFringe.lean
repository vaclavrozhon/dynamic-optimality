import Geometry.SplitPreferred

/-! An exact contraction of arbitrary disjoint terminal subtrees of the true
split tree. A surviving port has one proxy of height equal to its maximum.
Internal work in the terminal subtrees uses its actual inherited arrays. -/
namespace DequeSplit.Fringe
open DequeHeights DequeSplit

inductive Cut where
  | empty
  | port (l : Tree) (s : Int) (preferred : Bool) (r : Tree)
  | node (l : Cut) (s : Int) (preferred : Bool) (r : Cut)
  deriving Repr

namespace Cut

def fine : Cut → Tree
  | .empty => .nil
  | .port l s d r => .node l s d r
  | .node l s d r => .node l.fine s d r.fine

def coarse : Cut → Tree
  | .empty => .nil
  | .port _ s d _ => .node .nil s d .nil
  | .node l s d r => .node l.coarse s d r.coarse

def widths : Cut → List Nat
  | .empty => []
  | .port l _ _ r => [l.size+1+r.size]
  | .node l _ _ r => l.widths ++ 1 :: r.widths

@[simp] theorem widths_sum (F : Cut) : F.widths.sum=F.fine.size := by
  induction F <;> simp_all [widths,fine,Tree.size,Nat.add_assoc]

@[simp] theorem widths_len (F : Cut) : F.widths.length=F.coarse.size := by
  induction F <;> simp_all [widths,coarse,Tree.size,Nat.add_assoc] <;> omega

theorem widths_pos (F : Cut) : ∀w∈F.widths,0<w := by
  induction F with
  | empty => simp [widths]
  | port => simp [widths]; omega
  | node l s d r ih jh =>
    intro w m
    rcases List.mem_append.mp m with h|h
    · exact ih _ h
    · rcases List.mem_cons.mp h with rfl|h
      · decide
      · exact jh _ h

def parts (F : Cut) (hs : List Int) := cut F.widths hs

theorem parts_spec {F : Cut} {hs : List Int} (n : hs.length=F.fine.size) :
    sizes (F.parts hs)=F.widths ∧ (F.parts hs).flatten=hs :=
  cut_spec _ _ (by simpa using n)

theorem parts_non {F : Cut} {hs : List Int} (n : hs.length=F.fine.size) :
    ∀c∈F.parts hs,c≠[] := by
  intro c m eq
  have key : c.length∈sizes (F.parts hs) := List.mem_map_of_mem m
  rw [(parts_spec n).1] at key
  have := widths_pos F _ key
  simp [eq] at this

theorem cut_unpack (cs : Blocks) : cut (sizes cs) cs.flatten=cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [sizes,cut,List.take_append,List.drop_append] using ih

theorem parts_recover (F : Cut) (cs : Blocks) (h : sizes cs=F.widths) :
    F.parts cs.flatten=cs := by rw [parts,←h,cut_unpack]

theorem parts_node (l r : Cut) (s x : Int) (d : Bool) (L R : List Int)
    (nl : L.length=l.fine.size) (nr : R.length=r.fine.size) :
    (node l s d r).parts (L++x::R)=l.parts L ++ [x] :: r.parts R := by
  have e := parts_recover (.node l s d r) (l.parts L ++ [x] :: r.parts R)
    (by simp [sizes,widths,show (l.parts L).map List.length=l.widths from (parts_spec nl).1,
        show (r.parts R).map List.length=r.widths from (parts_spec nr).1])
  simpa [(parts_spec nl).2,(parts_spec nr).2] using e

theorem parts_after_up (F : Cut) (s x : Int) (R : List Int) (nr : R.length=F.fine.size) :
    F.parts (scanFrom s x R)=up s x (F.parts R) := by
  have e := parts_recover F (up s x (F.parts R)) (by rw [sizes_up,(parts_spec nr).1])
  rwa [flatten_up _ _ _ (parts_non nr),(parts_spec nr).2] at e

theorem parts_after_down (F : Cut) (s x : Int) (L : List Int) (nl : L.length=F.fine.size) :
    F.parts (scanBack s x L)=down s x (F.parts L) := by
  have e := parts_recover F (down s x (F.parts L)) (by rw [sizes_down,(parts_spec nl).1])
  rwa [flatten_down _ _ _ (parts_non nl),(parts_spec nl).2] at e

/-- Cost of actual internal rows in the subtrees selected as ports. -/
def internal : Cut → List Int → Nat
  | .empty,_ => 0
  | .port l s d r,hs => (Tree.node l s d r).cost hs
  | .node l s _ r,hs =>
    let x := (hs.drop l.fine.size).headD 0
    l.internal (scanBack s x (hs.take l.fine.size)) +
      r.internal (scanFrom s x (hs.drop (l.fine.size+1)))

theorem internal_node (l r : Cut) (s x : Int) (d : Bool) (L R : List Int)
    (nl : L.length=l.fine.size) :
    (node l s d r).internal (L++x::R) =
      l.internal (scanBack s x L)+r.internal (scanFrom s x R) := by
  have tail : L.drop (L.length+1)=[] := List.drop_eq_nil_of_le (by omega)
  simp [internal,←nl,List.drop_append,tail]


theorem dimensions (hs : List Int) (a b : Nat) (dim : hs.length=a+1+b) :
    ∃ L x R,hs=L++x::R ∧ L.length=a ∧ R.length=b := by
  have lt : a<hs.length := by omega
  have nl : (hs.take a).length=a := by simp [Nat.min_eq_left (Nat.le_of_lt lt)]
  have whole := List.take_append_drop a hs
  cases hd : hs.drop a with
  | nil =>
    have h := congrArg List.length hd
    simp at h
    omega
  | cons x R =>
    rw [hd] at whole
    have n := congrArg List.length whole
    simp [nl] at n
    exact ⟨hs.take a,x,R,whole.symm,nl,by omega⟩

theorem after_fresh {A : Tree} {s x : Int} {xs : List Int}
    (low : ∀v∈xs,v<s) (high : ∀t∈A.times,s<t) :
    A.Fresh (scanFrom s x xs) := by
  intro t mt v mv
  rcases scan_mem s x xs mv with rfl|m
  · exact high t mt
  · exact Int.lt_trans (low v m) (high t mt)

theorem after_fresh_back {A : Tree} {s x : Int} {xs : List Int}
    (low : ∀v∈xs,v<s) (high : ∀t∈A.times,s<t) :
    A.Fresh (scanBack s x xs) := by
  intro t ht v hv
  exact after_fresh (x:=x) (xs:=xs.reverse)
    (fun v m=>low v (List.mem_reverse.mp m)) high t ht v (List.mem_reverse.mp hv)

theorem contraction (F : Cut) (hs : List Int) (dim : hs.length=F.fine.size)
    (ord : F.fine.ordered) (fresh : F.fine.Fresh hs) :
    F.fine.cost hs ≤ F.internal hs + bank (F.parts hs) + 2*F.coarse.cost (tops (F.parts hs)) := by
  induction F generalizing hs with
  | empty => simp [fine,Tree.cost]
  | port => simp [fine,internal]; omega
  | node l s d r ih jh =>
    obtain ⟨L,x,R,rfl,nl,nr⟩ := dimensions hs _ _ dim
    have h := fresh s (by simp [fine,Tree.times])
    have fl : ∀v∈L,v<s := fun v m=>h v (by simp [m])
    have fr : ∀v∈R,v<s := fun v m=>h v (by simp [m])
    have hl : ∀t∈l.fine.times,s<t := fun t m=>ord.1 t (List.mem_append_left _ m)
    have hr : ∀t∈r.fine.times,s<t := fun t m=>ord.1 t (List.mem_append_right _ m)
    have left := ih (scanBack s x L) (by simp [scanBack,nl]) ord.2.1 (after_fresh_back fl hl)
    have right := jh (scanFrom s x R) (by simp [nr]) ord.2.2 (after_fresh fr hr)
    have nlpos := parts_non nl
    have nrpos := parts_non nr
    have al : ∀v∈(l.parts L).flatten,v<s := by simpa [(parts_spec nl).2] using fl
    have ar : ∀v∈(r.parts R).flatten,v<s := by simpa [(parts_spec nr).2] using fr
    have feeL := down_fee s x (l.parts L) nlpos al
    have feeR := up_fee s x (r.parts R) nrpos ar
    rw [(parts_spec nl).2] at feeL
    rw [(parts_spec nr).2] at feeR
    rw [parts_after_down l s x L nl,tops_down _ _ _ nlpos al] at left
    rw [parts_after_up r s x R nr,tops_up _ _ _ nrpos ar] at right
    have packedL : (tops (l.parts L)).length=l.coarse.size := by
      simpa [tops,sizes] using congrArg List.length (parts_spec nl).1
    have topx : top [x]=x := by simp [top]
    rw [fine,coarse,internal_node l r s x d L R nl,parts_node l r s x d L R nl nr,
        bank_append,bank_cons]
    have topjoin : tops (l.parts L ++ [x] :: r.parts R) =
        tops (l.parts L) ++ x :: tops (r.parts R) := by simp [tops,topx]
    rw [topjoin,Tree.cost_split _ _ _ _ _ _ _ nl,Tree.cost_split _ _ _ _ _ _ _ packedL]
    simp only [scanBack,List.count_reverse] at *
    omega

end Cut
end DequeSplit.Fringe
