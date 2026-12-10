import SplayTraversal.DateFirmLedger

/-! Initialization by negative search depth and replay at consecutive physical
dates. The dictionary is fixed and the word can repeat or omit any member. -/
namespace SplayTraversal.Physical.Date
open SplayTree BinaryTree SplayOrdinary

def Sharp (h : Height) : BinaryTree Nat → Prop
  | .nil => True
  | .node k l r => Cold h (h k) l ∧ Cold h (h k) r ∧ Sharp h l ∧ Sharp h r

theorem sharp_valid {h T} (sharp : Sharp h T) : Valid h T := by
  induction T with
  | nil => trivial
  | node k l r il ir =>
    exact ⟨⟨.L,.cold sharp.1⟩,⟨.R,.cold sharp.2.1⟩,il sharp.2.2.1,ir sharp.2.2.2⟩

theorem sharp_firm {h T} (sharp : Sharp h T) : ∀y∈T,Firm h T y := by
  induction T with
  | nil => exact fun y m=>(not_mem_nil y m).elim
  | node k l r il ir =>
    intro y m
    rcases mem_node_iff.1 m with rfl|left|right
    · exact ⟨l,r,.root,sharp.1,sharp.2.1⟩
    · obtain ⟨a,b,sub,lo,hi⟩:=il sharp.2.2.1 _ left;exact ⟨a,b,.left sub,lo,hi⟩
    · obtain ⟨a,b,sub,lo,hi⟩:=ir sharp.2.2.2 _ right;exact ⟨a,b,.right sub,lo,hi⟩

private theorem sharp_depth {h : Height} {T : BinaryTree Nat} (bst : T.IsBST)
    (t : Int) (eq : ∀z∈T,h z=t-((descend T z).2.length : Int)) : Sharp h T := by
  induction T generalizing t with
  | nil => trivial
  | node k l r il ir =>
    have head : h k=t := by simpa [descend_node_eq] using eq k Mem.here
    have left (z : Nat) (m : z∈l) :
        h z=(t-1)-((descend l z).2.length : Int) := by
      have e:=eq z (.left m)
      rw [descend_node_lt (lt_of_IsBST_left _ _ _ bst m)] at e
      simp at e
      omega
    have right (z : Nat) (m : z∈r) :
        h z=(t-1)-((descend r z).2.length : Int) := by
      have e:=eq z (.right m)
      rw [descend_node_gt (gt_of_IsBST_right _ _ _ bst m)] at e
      simp at e
      omega
    exact ⟨fun z m=>by rw [head,left z m];omega,
      fun z m=>by rw [head,right z m];omega,
      il (IsBST_left_of_IsBST bst) _ left,ir (IsBST_right_of_IsBST bst) _ right⟩

theorem initial_sharp {T : BinaryTree Nat} (bst : T.IsBST) : Sharp (initial T) T :=
  sharp_depth bst 0 (fun _ _=>by simp [initial])

theorem initial_valid {T : BinaryTree Nat} (bst : T.IsBST) : Valid (initial T) T :=
  sharp_valid (initial_sharp bst)

theorem initial_firm {T : BinaryTree Nat} (bst : T.IsBST) : ∀y∈T,Firm (initial T) T y :=
  sharp_firm (initial_sharp bst)

theorem initial_fresh (T : BinaryTree Nat) : Cold (initial T) 1 T := by
  intro z _;simp [initial];omega

theorem next_member {T : BinaryTree Nat} {z x : Nat} : z∈splay T x ↔ z∈T := by
  simp only [mem_iff_mem_toKeyList,toKeyList_splay]

theorem next_fresh {h : Height} {t : Nat} {T : BinaryTree Nat} (x : Nat)
    (fresh : Cold h (t:Int) T) :
    Cold (paint h (t:Int) T x) ((t+1:Nat):Int) (splay T x) := by
  intro z m;have old:=fresh z (next_member.1 m)
  by_cases hit : z∈visited T x
  · simp [paint,hit]
  · simp [paint,hit];omega

theorem run_keys (T : BinaryTree Nat) (h : Height) (t : Nat) (w : List Nat) :
    (runFrom t T h w).1.toKeyList=T.toKeyList := by
  induction w generalizing T h t with
  | nil => rfl
  | cons x xs ih => exact (ih ..).trans (toKeyList_splay T x)

theorem run_invariant {T : BinaryTree Nat} {h : Height} {t : Nat} (w : List Nat)
    (bst : T.IsBST) (fresh : Cold h (t:Int) T) (valid : Valid h T)
    (has : ∀z∈w,z∈T) : let result:=runFrom t T h w
    result.1.IsBST ∧ Valid result.2 result.1 ∧ Cold result.2 ((t+w.length:Nat):Int) result.1 := by
  induction w generalizing t T h with
  | nil => simpa [runFrom] using And.intro bst (And.intro valid fresh)
  | cons x xs ih =>
    have nbst:=IsBST_splay T x bst
    have nv:=row_valid bst (has _ (.head _)) fresh valid
    have tail:=ih nbst (next_fresh x fresh) nv (fun z m=>next_member.2 (has z (.tail _ m)))
    simpa [runFrom,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail

theorem history_valid {T : BinaryTree Nat} (w : List Nat) (bst : T.IsBST) (has : ∀z∈w,z∈T) :
    Valid (history T w).2 (history T w).1 :=
  (run_invariant (t:=1) w bst (initial_fresh T) (initial_valid bst) has).2.1

/-- The intervening literal searches omit a particular vertex. -/
def Skipped (T : BinaryTree Nat) (y : Nat) : List Nat → Prop
  | [] => True
  | z::zs => y∉visited T z ∧ Skipped (splay T z) y zs

theorem firm_at_next {T : BinaryTree Nat} {h : Height} {y : Nat} (t : Nat)
    (w : List Nat) (bst : T.IsBST) (has : ∀z∈w,z∈T)
    (firm : Firm h T y) (skip : Skipped T y w) :
    Firm (runFrom t T h w).2 (runFrom t T h w).1 y := by
  induction w generalizing T h t with
  | nil => exact firm
  | cons z zs ih =>
    exact ih _ (IsBST_splay T z bst) (fun k m=>next_member.2 (has k (.tail _ m)))
      (firm_survives bst (has _ (.head _)) firm skip.1) skip.2

/-- Every named same-direction loser is a strict closed-rank record on its
first subsequent true visit, even across arbitrary successful operations. -/
theorem loser_next_strict {T : BinaryTree Nat} {h : Height} {x y z t : Nat}
    (w : List Nat) (bst : T.IsBST) (has : x∈T) (fresh : Cold h (t:Int) T)
    (valid : Valid h T) (loser : y∈losses (descend T x).2) (keys : ∀v∈w,v∈T)
    (skip : Skipped (splay T x) y w) (target : z∈T)
    (hit : y∈visited (runFrom (t+1) (splay T x) (paint h (t:Int) T x) w).1 z) :
    let R:=runFrom (t+1) (splay T x) (paint h (t:Int) T x) w
    Strict R.2 R.1 z y := by
  have f:=firm_at_next (t+1) w (IsBST_splay T x bst) (fun a m=>next_member.2 (keys a m))
    (native_loser_firm bst has fresh valid loser) skip
  have eq:=run_keys (splay T x) (paint h (t:Int) T x) (t+1) w
  exact firm_strict (IsBST_of_toKeyList_eq eq (IsBST_splay T x bst))
    (mem_iff_mem_toKeyList.2 (eq ▸ mem_iff_mem_toKeyList.1 (next_member.2 target))) f hit

#print axioms history_valid
#print axioms loser_next_strict
end SplayTraversal.Physical.Date
