import Geometry.SplitPacking
import Geometry.BlockVisibility
import Geometry.UnderBoth

namespace DequeSplit
open DequeHeights

noncomputable def bank (cs : Blocks) := (cs.map DequeBlocks.potential).sum

@[simp] theorem bank_cons (c : List Int) (cs : Blocks) :
    bank (c::cs)=DequeBlocks.potential c + bank cs := rfl

@[simp] theorem bank_append (a b : Blocks) : bank (a++b)=bank a+bank b := by simp [bank]

@[simp] theorem bank_flip (cs : Blocks) : bank (flip cs)=bank cs := by
  simp [bank,flip,List.map_reverse,List.map_map,Function.comp_def,DequeBlocks.potential_reverse]

theorem bank_le (cs : Blocks) : bank cs≤2*cs.flatten.length := by
  induction cs with
  | nil => simp [bank]
  | cons c cs ih =>
    have := DequeBlocks.potential_le c
    simp only [bank_cons,List.flatten_cons,List.length_append]; omega

theorem up_charge (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[]) (fresh : ∀v∈cs.flatten,v<s) :
    (up s b cs).flatten.count s + bank (up s b cs) ≤ bank cs + 2*((tops (up s b cs)).count s) := by
  induction cs generalizing b with
  | nil => simp [up,bank,tops]
  | cons c cs ih =>
    have fc : ∀v∈c,v<s := fun v m=>fresh v (by simp [m])
    have fee := DequeBlocks.scan_pay s b c fc
    rw [top_count s b c (non c (by simp)) fc] at fee
    have rest := ih (max b (top c)) (fun d m=>non d (by simp [m])) (fun v m=>fresh v (by simp [m]))
    simp only [up,List.flatten_cons,List.count_append,bank_cons,tops,List.map_cons,List.count_cons]
    unfold tops at rest
    by_cases yes : top (scanFrom s b c)=s <;> simp [yes] at fee ⊢ <;> omega

theorem fresh_tops (s : Int) (cs : Blocks) (non : ∀c∈cs,c≠[]) (fresh : ∀v∈cs.flatten,v<s) :
    DequeEquiv.Fresh s (tops cs) := by
  intro i hi
  have m : DequeEquiv.atHeight (tops cs) i ∈ tops cs := by
    simp [DequeEquiv.atHeight,List.getElem?_eq_getElem hi,List.getElem_mem]
  obtain ⟨c,hc,e⟩ := List.mem_map.mp m
  exact e ▸ fresh _ (List.mem_flatten.mpr ⟨c,hc,top_mem (non c hc)⟩)

def scanBack (s b : Int) (xs : List Int) := (scanFrom s b xs.reverse).reverse

theorem up_fee (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[]) (fresh : ∀v∈cs.flatten,v<s) :
    (scanFrom s b cs.flatten).count s + bank (up s b cs) ≤
      bank cs + 2*(scanFrom s b (tops cs)).count s := by
  simpa only [flatten_up _ _ _ non,tops_up _ _ _ non fresh] using up_charge s b cs non fresh

theorem down_fee (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[]) (fresh : ∀v∈cs.flatten,v<s) :
    (scanBack s b cs.flatten).count s + bank (down s b cs) ≤
      bank cs + 2*(scanFrom s b (tops cs).reverse).count s := by
  have n : ∀c∈flip cs,c≠[] := by
    intro c m; obtain ⟨d,k,rfl⟩ := List.mem_map.mp m; simpa using non d (List.mem_reverse.mp k)
  have f : ∀v∈(flip cs).flatten,v<s := by simpa using fresh
  simpa [scanBack,down] using up_fee s b (flip cs) n f

theorem tops_down (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[]) (fresh : ∀v∈cs.flatten,v<s) :
    tops (down s b cs) = (scanFrom s b (tops cs).reverse).reverse := by
  have n : ∀c∈flip cs,c≠[] := by
    intro c m; obtain ⟨d,k,rfl⟩ := List.mem_map.mp m; simpa using non d (List.mem_reverse.mp k)
  have f : ∀v∈(flip cs).flatten,v<s := by simpa using fresh
  simp [down,tops_up s b (flip cs) n f]

theorem source_left (s x : Int) (L : List Int) (fresh : ∀v∈L++[x],v<s) :
    1+(scanBack s x L).count s≤DequeBlocks.potential (L++[x]) := by
  have h : ∀v∈x::L.reverse,v<s := by
    intro v m; apply fresh; simpa [List.mem_cons,or_comm] using m
  have fee := DequeBlocks.source_pay s x L.reverse h
  have rev := DequeBlocks.potential_reverse (L++[x])
  simpa [scanBack,←rev] using fee

end DequeSplit
