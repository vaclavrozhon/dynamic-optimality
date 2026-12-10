import SplayTraversal.PostorderRecordCore
import SplayLaminar.SparseLossPublic

/-! In an arbitrary finite successful Splay history, all comparisons above
the previous maximum cost only the static footprint of the original word. -/
namespace SplayTraversal.Physical.Record
open SplayLaminar.Preorder SplayTree SplayPath BinaryTree SplayOrdinary DequeSplay.StaticPath.Blocks Finset

def selected (m : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => if m < x then x::selected x xs else selected m xs

def upperBill (T:BinaryTree Nat) (m:Nat) : List Nat → Nat
  | [] => 0
  | x::xs => ((visited T x).filter (fun y=>m < y)).length +
       upperBill (splay T x) (max m x) xs

def recordWord : List Nat → List Nat
  | [] => []
  | x::xs => x::selected x xs

def envelopeBill (T:BinaryTree Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (visited T x).length + upperBill (splay T x) x xs

theorem length_path {T:BinaryTree Nat} {x:Nat} (o:T.IsBST) (m:x ∈ T) :
    (visited T x).length=(descend T x).2.length+1 := by
  rw [visited_native o m];simp

theorem transfer {T U B:BinaryTree Nat} {m:Nat} (trueTail:UpperTail m T B)
    (simTail:UpperTail m U B) (bt:T.IsBST) (bu:U.IsBST) (w:List Nat)
    (has:∀x ∈ w,x ∈ T ∧ x ∈ U) : upperBill T m w ≤ VisitCost U (selected m w) := by
  induction w generalizing T U B m with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨xt,xu⟩:=has x List.mem_cons_self
    by_cases high: m < x
    · have b1 := trueTail.next_right bt xt high
      have b2 := simTail.next_right bu xu high
      have nextU:=fresh_tail U bu xu
      rw [b2,b1.symm] at nextU
      have p:=ih (fresh_tail T bt xt) nextU (IsBST_splay T x bt) (IsBST_splay U x bu) (by
        intro z zm
        obtain ⟨u,v⟩:=has z (List.mem_cons_of_mem _ zm)
        exact ⟨(key_splay ..).2 u,(key_splay ..).2 v⟩)
      have limit:=List.length_filter_le (fun y=>decide (m < y)) (l:=visited U x)
      rw [simTail.full_path bu xu high,length_path bu xu] at limit
      simpa only [upperBill,VisitCost,selected,if_pos high,max_eq_right high.le,trueTail.full_path bt xt high] using
        Nat.add_le_add limit p
    · have low:=Nat.le_of_not_gt high
      have p:=ih (trueTail.untouched bt xt low) simTail (IsBST_splay T x bt) bu (by
        intro z zm
        obtain ⟨u,v⟩:=has z (List.mem_cons_of_mem _ zm)
        exact ⟨(key_splay ..).2 u,v⟩)
      simpa only [upperBill,selected,if_neg high,max_eq_left low,trueTail.no_visits bt xt low,
        List.length_nil,Nat.zero_add] using p

theorem initial_transfer (T:BinaryTree Nat) (bst:T.IsBST) (w:List Nat) (has:∀x ∈ w,x ∈ T) :
    envelopeBill T w ≤ VisitCost T (recordWord w) := by
  cases w with
  | nil => exact Nat.le_refl _
  | cons x xs =>
    have xm:=has x List.mem_cons_self
    have e:=fresh_tail T bst xm
    have b:=IsBST_splay T x bst
    have p:=transfer e e b b xs (fun z zm=>by
      have m: z ∈ splay T x := (key_splay ..).2 (has z (List.mem_cons_of_mem _ zm))
      exact ⟨m,m⟩)
    simpa [envelopeBill,recordWord,VisitCost,length_path bst xm] using
      Nat.add_le_add_left p ((visited T x).length)

theorem selected_large {x m:Nat} {w:List Nat} (mem:x ∈ selected m w) : m < x := by
  induction w generalizing m with
  | nil => simp [selected] at mem
  | cons a as ih =>
    by_cases hi:m < a
    · rw [selected,if_pos hi,List.mem_cons] at mem
      exact mem.elim (fun xr=>xr ▸ hi) (fun v=>hi.trans (ih v))
    · rw [selected,if_neg hi] at mem
      exact ih mem

theorem selected_order (w:List Nat) (m:Nat) : (selected m w).Pairwise (· < ·) := by
  induction w generalizing m with
  | nil => exact .nil
  | cons x xs ih =>
    by_cases high:m < x
    · simpa only [selected,if_pos high,List.pairwise_cons] using And.intro
        (fun z (zm:z ∈ selected x xs)=>selected_large zm) (ih x)
    · simpa only [selected,if_neg high] using ih m

theorem selected_sublist (w:List Nat) (m:Nat) : (selected m w).Sublist w := by
  induction w generalizing m with
  | nil => rfl
  | cons x xs ih =>
    by_cases high:m < x
    · simpa only [selected,if_pos high] using (ih x).cons₂ x
    · simpa only [selected,if_neg high] using (ih m).cons x

theorem envelope_linear : ∃C:Nat,∀ (T:BinaryTree Nat) (w:List Nat), T.IsBST →
    (∀x ∈ w,x ∈ T) → envelopeBill T w ≤ C*(SplayTraversal.Sparse.footprint T w).card := by
  obtain ⟨C,bill⟩:=SplayTraversal.Sparse.ordinary_partial_avoiding_tight
  refine ⟨C,?_⟩
  intro T w bst has
  have sub:(recordWord w).Sublist w:=by
    cases w with
    | nil => rfl
    | cons x xs => exact (selected_sublist xs x).cons₂ x
  have inc:(recordWord w).Pairwise (· < ·):=by
    cases w with
    | nil => exact .nil
    | cons x xs => exact List.pairwise_cons.mpr ⟨fun _ m=>selected_large m,selected_order xs x⟩
  have av:SplayTraversal.Pattern.Avoids (recordWord w):=by
    intro a b c pattern ca _
    have ac := (List.pairwise_cons.mp (inc.sublist pattern)).1 c (by simp)
    omega
  have bound:=(bill T _ bst inc.nodup av (fun z m=>has _ (sub.subset m))).2.1
  apply (initial_transfer _ bst _ has).trans
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y ym
  obtain ⟨x,m,h⟩:=mem_biUnion.mp ym
  exact mem_biUnion.mpr ⟨x,List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp m)),h⟩

end SplayTraversal.Physical.Record
#print axioms SplayTraversal.Physical.Record.envelope_linear
