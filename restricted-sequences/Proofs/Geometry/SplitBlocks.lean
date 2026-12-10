import Geometry.SplitTree
import Geometry.ArmEquivalence

/-! Partitioning a static interval into consecutive chunks commutes with
both outward record scans after each chunk is represented by its maximum. -/
namespace DequeSplit
open DequeHeights

abbrev Blocks := List (List Int)

def top (xs : List Int) : Int := xs.max?.getD 0

def tops (cs : Blocks) := cs.map top
def sizes (cs : Blocks) := cs.map List.length
def flip (cs : Blocks) : Blocks := cs.reverse.map List.reverse

def up (s b : Int) : Blocks → Blocks
  | [] => []
  | c::cs => scanFrom s b c :: up s (max b (top c)) cs

def down (s b : Int) (cs : Blocks) := flip (up s b (flip cs))

@[simp] theorem flip_flip (cs : Blocks) : flip (flip cs)=cs := by
  simp [flip,List.map_reverse,List.map_map,Function.comp_def]

@[simp] theorem flatten_flip (cs : Blocks) : (flip cs).flatten=cs.flatten.reverse := by
  simp [flip,List.reverse_flatten,List.map_reverse]

@[simp] theorem sizes_flip (cs : Blocks) : sizes (flip cs)=(sizes cs).reverse := by
  simp [sizes,flip,List.map_map,List.map_reverse,Function.comp_def]

@[simp] theorem sizes_up (s b : Int) (cs : Blocks) : sizes (up s b cs)=sizes cs := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => simp [sizes,up,sizes] at ih ⊢; exact ih _

@[simp] theorem sizes_down (s b : Int) (cs : Blocks) : sizes (down s b cs)=sizes cs := by simp [down]

theorem top_eq {c : List Int} (non : c≠[]) : top c = c.max non := by
  simp [top,List.max?_eq_some_max non]

theorem top_mem {c : List Int} (non : c≠[]) : top c ∈ c := top_eq non ▸ List.max_mem non

theorem le_top {v : Int} {c : List Int} (h : v∈c) : v≤top c := by
  rw [top_eq (List.ne_nil_of_mem h)]
  exact List.le_max_of_mem h

@[simp] theorem top_reverse (c : List Int) : top c.reverse=top c := by
  by_cases n : c=[]
  · simp [n]
  · have nr : c.reverse≠[] := by simpa using n
    apply Int.le_antisymm
    · apply le_top; simpa using top_mem nr
    · apply le_top; simpa using top_mem n

@[simp] theorem tops_flip (cs : Blocks) : tops (flip cs)=(tops cs).reverse := by
  simp [tops,flip,List.map_map,List.map_reverse,Function.comp_def]

theorem scan_append (s b : Int) (p q : List Int) :
    scanFrom s b (p++q)=scanFrom s b p ++ scanFrom s (p.foldl max b) q := by
  induction p generalizing b with
  | nil => simp [scanFrom]
  | cons y ys ih =>
    by_cases h : b<y
    · simp [scanFrom,h,Int.max_eq_right (Int.le_of_lt h),ih]
    · simp [scanFrom,h,Int.max_eq_left (Int.not_lt.mp h),ih]

theorem flatten_up (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[]) :
    (up s b cs).flatten=scanFrom s b cs.flatten := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    have hc := non c (by simp)
    simp [up,scan_append,List.foldl_max_eq_max hc,←top_eq hc,ih _ (fun d h=>non d (by simp [h]))]

theorem flatten_down (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[]) :
    (down s b cs).flatten=(scanFrom s b cs.flatten.reverse).reverse := by
  unfold down
  rw [flatten_flip,flatten_up,flatten_flip]
  intro c mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  simpa using non d (List.mem_reverse.mp hd)

theorem scan_mem (s b : Int) (c : List Int) {v : Int} (mem : v∈scanFrom s b c) : v=s ∨ v∈c := by
  induction c generalizing b with
  | nil => simp [scanFrom] at mem
  | cons x xs ih =>
    by_cases hit : b<x
    · simp only [scanFrom,hit,ite_true,List.mem_cons] at mem
      rcases mem with eq|m
      · exact Or.inl eq
      · exact (ih _ m).imp_right (List.mem_cons_of_mem x)
    · simp only [scanFrom,hit,ite_false,List.mem_cons] at mem
      rcases mem with eq|m
      · simp [eq]
      · exact (ih _ m).imp_right (List.mem_cons_of_mem x)

theorem stamp_mem (s b : Int) (c : List Int) (fresh : ∀x∈c,x<s) :
    s∈scanFrom s b c ↔ ∃x∈c,b<x := by
  induction c generalizing b with
  | nil => simp [scanFrom]
  | cons x xs ih =>
    have fx := fresh x (by simp)
    have rest := ih b (fun y hy=>fresh y (by simp [hy]))
    by_cases hit : b<x
    · simp [scanFrom,hit]
    · simp [scanFrom,hit,show s≠x by omega,rest]

theorem top_up_one (s b : Int) (c : List Int) (non : c≠[]) (fresh : ∀x∈c,x<s) :
    top (scanFrom s b c) = if b<top c then s else top c := by
  by_cases hit : b<top c
  · rw [ite_eq_left hit]
    have mem := (stamp_mem s b c fresh).2 ⟨top c,top_mem non,hit⟩
    apply Int.le_antisymm _ (le_top mem)
    have occ := top_mem (List.ne_nil_of_mem mem)
    rcases scan_mem _ _ _ occ with eq|old
    · omega
    · exact Int.le_of_lt (fresh _ old)
  · rw [ite_eq_right hit,scanFrom_le]
    intro x hx; have := le_top hx; omega

theorem top_count (s b : Int) (c : List Int) (non : c≠[]) (fresh : ∀x∈c,x<s) :
    (if (scanFrom s b c).count s=0 then 0 else 1) =
      (if top (scanFrom s b c)=s then (1:Nat) else 0) := by
  have lt := fresh _ (top_mem non)
  rw [top_up_one s b c non fresh]
  by_cases hit : b<top c
  · have mem := (stamp_mem s b c fresh).2 ⟨top c,top_mem non,hit⟩
    simp [hit,Nat.ne_of_gt (List.count_pos_iff.mpr mem)]
  · have neg : s∉scanFrom s b c := fun mem=> by
      obtain ⟨x,m,yes⟩ := (stamp_mem s b c fresh).1 mem
      have := le_top m; omega
    simp [hit,List.count_eq_zero.mpr neg,show top c≠s by omega]

theorem tops_up (s b : Int) (cs : Blocks) (non : ∀c∈cs,c≠[])
    (fresh : ∀v∈cs.flatten,v<s) : tops (up s b cs)=scanFrom s b (tops cs) := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih =>
    have hc := non c (by simp)
    have fc : ∀x∈c,x<s := fun x m=>fresh x (by simp [m])
    have rest := ih (max b (top c)) (fun d m=>non d (by simp [m])) (fun x m=>fresh x (by simp [m]))
    unfold tops at rest ⊢
    by_cases hit : b<top c
    · simp [up,scanFrom,top_up_one s b c hc fc,hit,Int.max_eq_right (Int.le_of_lt hit)] at rest ⊢; exact rest
    · simp [up,scanFrom,top_up_one s b c hc fc,hit,Int.max_eq_left (Int.not_lt.mp hit)] at rest ⊢; exact rest

end DequeSplit
