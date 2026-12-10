import SplayLaminar.CappedPairCost

/-! A matched rotation on the actual far contour changes exactly one
    smaller-ancestor relation. Same-color operations can affect the
    near-side packet process at most once per touched color run. -/
namespace SplayLaminar.Arm.Capped
open SplayTraversal.Fringe DequeSplay DequeSplay.RightCompiler Finset Classical
noncomputable section

abbrev Edge := Nat × Option Nat

def holders (p : Option Nat) : Tree → Multiset Edge
  | .nil => 0
  | .node x l r => {(x,p)} + holders p l + holders (some x) r

def oldEdges : Matching → Multiset Edge
  | .done _ => 0
  | .single _ _ m => oldEdges m
  | .pair a _ b _ m => {(b,some a)} + oldEdges m

def newEdges (p : Option Nat) : Matching → Multiset Edge
  | .done _ => 0
  | .single a _ m => newEdges (some a) m
  | .pair _ _ b _ m => {(b,p)} + newEdges (some b) m

theorem replace_holders (m : Matching) (p : Option Nat) :
    holders p m.before + newEdges p m = holders p m.after + oldEdges m := by
  induction m generalizing p with
  | done t => rfl
  | single a A m ih =>
    simp only [Matching.before,Matching.after,holders,newEdges,oldEdges,add_assoc]
    rw [ih]
  | pair a A b B m ih =>
    simp only [Matching.before,Matching.after,holders,newEdges,oldEdges]
    calc
      _ = (holders (some b) m.before + newEdges (some b) m) +
              ({(a,p)}+holders p A+{(b,some a)}+holders (some a) B+{(b,p)}) := by ac_rfl
      _ = _ := by rw [ih]; ac_rfl

def entries (old : Option Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (if old=some c then 0 else 1) + entries (some c) cs

def resets (f : Nat → Nat) (old : Option Nat) : Matching → Nat
  | .done _ => 0
  | .single x _ m => resets f (some (f x)) m
  | .pair x _ y _ m =>
    (if f x=f y ∧ old=some (f y) then 0 else 1) + resets f (some (f y)) m

theorem reset_entries (f : Nat → Nat) (m : Matching) (old : Option Nat) :
    resets f old m ≤ entries old ((contacts m).map f) := by
  induction m generalizing old with
  | done t => rfl
  | single x X m ih =>
    simp only [resets,contacts,List.map_cons,entries]
    exact (ih _).trans (Nat.le_add_left ..)
  | pair x X y Y m ih =>
    simp only [resets,contacts,List.map_cons,entries]
    have small := ih (some (f y))
    have fee : (if f x=f y ∧ old=some (f y) then 0 else 1) ≤
        (if old=some (f x) then 0 else 1) + (if some (f x)=some (f y) then 0 else 1) := by
      by_cases same : f x=f y <;> by_cases prev : old=some (f x) <;> simp_all
    omega

private theorem insertCount (x : Nat) (S : Finset Nat) :
    (insert x S).card=(S.erase x).card+1 := by
  by_cases mem:x∈S
  · rw [insert_eq_of_mem mem]; exact (card_erase_add_one mem).symm
  · rw [erase_eq_of_notMem mem,card_insert_of_notMem mem]

private theorem clipped_entries (l : List Nat) (p : Nat) (ord : l.Pairwise (·≤·))
    (starts : ∀y∈l,p≤y) : entries (some p) l ≤ (l.toFinset.erase p).card := by
  induction l generalizing p with
  | nil => simp [entries]
  | cons x xs ih =>
    have le := starts x List.mem_cons_self
    have lo := List.pairwise_cons.mp ord
    have small := ih x lo.2 lo.1
    by_cases same : p=x
    · subst p
      simpa [entries] using small
    · have no:p∉xs.toFinset := by
        intro h
        have :=lo.1 p (List.mem_toFinset.mp h)
        omega
      have more : ((insert x xs.toFinset).erase p).card=(xs.toFinset.erase x).card+1 := by
        rw [erase_eq_of_notMem (by simp [same,no])]
        exact insertCount x _
      simpa only [entries,Option.some.injEq,same,ite_false,Nat.add_comm 1,List.toFinset_cons,more] using
        Nat.add_le_add_right small 1

theorem reset_color_count (f : Nat → Nat) (mono : Monotone f) (m : Matching)
    (ord : m.before.Ordered) (p : Option Nat) :
    resets f p m ≤ (colors f (contacts m)).card := by
  have sorted := (spine_order m.before ord).2
  rw [contour_before] at sorted
  have names : ((contacts m).map f).Pairwise (·≤·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_append.mp sorted).1.imp (fun h=>mono h.le)
  have count : (colors f (contacts m)).card=((contacts m).map f).toFinset.card := by
    congr 1
    ext c
    simp [colors,List.mem_map]
  rw [count]
  apply (reset_entries f m p).trans
  generalize hc:(contacts m).map f=ls at names ⊢
  cases ls with
  | nil => simp [entries]
  | cons x xs =>
    have head:=List.pairwise_cons.mp names
    have small:=clipped_entries xs x head.2 head.1
    have exactCount : (insert x xs.toFinset).card=(xs.toFinset.erase x).card+1 := by
      exact insertCount x _
    simp only [entries,List.toFinset_cons,exactCount]
    split <;> omega

end
end SplayLaminar.Arm.Capped
#print axioms SplayLaminar.Arm.Capped.replace_holders
#print axioms SplayLaminar.Arm.Capped.reset_color_count
