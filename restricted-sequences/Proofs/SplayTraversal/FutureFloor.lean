module
public import SplayTraversal.PairBlocks

/-! The minimum query value from the current date to the end, and the
terminal-left-subtree case of the lower-frame retirement argument. -/
@[expose] public section
namespace SplayTraversal.Physical
open SplayTree BinaryTree SplayOrdinary
variable {m : Nat}

def futureRanks (w : Fin m→Nat) (i : Fin m) : Finset Nat := (Finset.Ici i).image w

theorem future_nonempty (w : Fin m→Nat) (i : Fin m) : (futureRanks w i).Nonempty :=
  ⟨w i,Finset.mem_image.mpr ⟨i,Finset.mem_Ici.mpr le_rfl,rfl⟩⟩

def floorKey (w : Fin m→Nat) (i : Fin m) := (futureRanks w i).min' (future_nonempty w i)

theorem floor_le (w : Fin m→Nat) {i j : Fin m} (le : i≤j) : floorKey w i≤w j :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,Finset.mem_Ici.mpr le,rfl⟩)

theorem floor_attained (w : Fin m→Nat) (i : Fin m) : ∃j,i≤j ∧ w j=floorKey w i := by
  obtain ⟨j,jm,eq⟩:=Finset.mem_image.mp (Finset.min'_mem (futureRanks w i) (future_nonempty w i))
  exact ⟨j,Finset.mem_Ici.mp jm,eq⟩

theorem floor_mono (w : Fin m→Nat) {i j : Fin m} (ij : i≤j) : floorKey w i≤floorKey w j := by
  obtain ⟨k,jk,eq⟩:=floor_attained w j
  rw [←eq]; exact floor_le w (ij.trans jk)

theorem old_below_floor {w : Fin m→Nat} (av : Avoid231 w) (distinct : Function.Injective w)
    {i u : Fin m} (older : u < i) (lower : w u<w i) : w u<floorKey w i := by
  obtain ⟨j,ij,eq⟩:=floor_attained w i
  rw [←eq]; exact past_lower_safe w av distinct older ij lower

def Closed (w : Fin m→Nat) (i : Fin m) : Prop := ∀j : Fin m,i < j → w i≤w j

theorem next_of_not_closed {w : Fin m→Nat} (av : Avoid231 w) (distinct : Function.Injective w)
    {i : Fin m} (nc : ¬Closed w i) :
    ∃j : Fin m,j.val=i.val+1 ∧ w j<w i := by
  classical
  unfold Closed at nc
  push Not at nc
  obtain ⟨k,ik,lower⟩:=nc
  let j : Fin m:=⟨i.val+1,by have := k.isLt;change i.val<k.val at ik; omega⟩
  refine ⟨j,rfl,?_⟩
  have ij : i < j := Nat.lt_succ_self _
  have jk : j ≤ k := ik
  rcases eq_or_lt_of_le jk with equal|jk
  · rwa [equal]
  · have stop:=av i j k ij jk lower
    exact lt_of_le_of_ne (le_of_not_gt stop) (distinct.ne (ne_of_gt ij))

theorem closed_final {t : BinaryTree Nat} (w : Fin m→Nat) (bst : t.IsBST) (has : ∀i,w i∈t)
    {u j : Fin m} (old : u < j) (closed : Closed w u) {z : Nat}
    (spent : z∈spineWinners (splaySeq t w u.castSucc) (w u) (floorKey w u)) :
    z∉visited (splaySeq t w j.castSucc) (w j) := by
  obtain ⟨l,r,shape,pre⟩:=low_winner_root (c:=floorKey w u) (seq_bst bst _ _) (seq_member (has u) _ _)
  have after : splaySeq t w u.succ=.node (w u) l r := (splaySeq_succ _ _ _).trans shape
  have bst2:=seq_bst bst w u.succ
  rw [after] at bst2
  have whole : WholeSubtree l (splaySeq t w u.succ) := by rw [after]; exact .left .root
  have miss (a : Fin m) (ua : u<a) : w a∉l :=
    fun h=>Nat.not_lt_of_ge (closed a ua) (lt_of_IsBST_left _ _ _ bst2 h)
  have saved:=seq_frozen w bst has u.succ j.castSucc (show u.val+1 ≤ j.val from old) whole
    (fun a ua _=>miss a ua)
  have inL : z∈l := right_keys _ (pre.sublist.subset spent)
  exact missed_keys (seq_bst bst _ _) (seq_member (has j) _ _) saved (miss j old) inL

#print axioms old_below_floor
#print axioms closed_final
end SplayTraversal.Physical
